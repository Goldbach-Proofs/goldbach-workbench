"""Pure-Lean parallel DAG compiler with content-addressed .olean cache and adaptive OOM backoff.

Designed for non-root Linux workstations and WSL2: zero Docker, zero systemd requirement,
zero pip dependencies. Uses Linux `os.wait4` for accurate kernel peak RSS measurement.
"""
from __future__ import annotations

import concurrent.futures
import os
import re
import shutil
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .config import WorkbenchConfig, discover_base_olean_dirs
from .merger import WorkspaceGraph

DEFAULT_OOM_LADDER: tuple[tuple[int, int], ...] = (
    (8, 2),
    (4, 2),
    (2, 2),
    (2, 1),
    (1, 1),
)

_OOM_TEXT_RE = re.compile(
    r"std::bad_alloc|out of memory|cannot allocate memory|memory exhausted|maximum amount of memory|killed by signal 9",
    re.IGNORECASE,
)


@dataclass
class ModuleBuildResult:
    module: str
    package: str
    cache_key: str
    ok: bool
    cache_hit: bool = False
    wall_s: float = 0.0
    peak_rss_mb: float = 0.0
    olean_bytes: int = 0
    olean_path: str = ""
    error_code: str = ""
    diagnostic: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "package": self.package,
            "cache_key": self.cache_key,
            "ok": self.ok,
            "cache_hit": self.cache_hit,
            "wall_s": round(self.wall_s, 3),
            "peak_rss_mb": round(self.peak_rss_mb, 2),
            "olean_bytes": self.olean_bytes,
            "olean_path": self.olean_path,
            "error_code": self.error_code,
            "diagnostic": self.diagnostic,
        }


@dataclass
class DagBuildSummary:
    ok: bool
    total_modules: int
    compiled_count: int
    cache_hits: int
    failed_count: int
    wall_s: float
    peak_rss_mb: float
    backoff_steps: int
    results: dict[str, ModuleBuildResult] = field(default_factory=dict)
    error_summary: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "total_modules": self.total_modules,
            "compiled_count": self.compiled_count,
            "cache_hits": self.cache_hits,
            "failed_count": self.failed_count,
            "wall_s": round(self.wall_s, 3),
            "peak_rss_mb": round(self.peak_rss_mb, 2),
            "backoff_steps": self.backoff_steps,
            "error_summary": self.error_summary,
            "results": {k: v.to_dict() for k, v in self.results.items()},
        }


class LocalArtifactCache:
    """Content-addressed .olean + .ilean cache with atomic writes and 0ms hardlink materialization."""

    def __init__(self, cache_dir: Path) -> None:
        self.olean_dir = cache_dir / "olean"
        self.ilean_dir = cache_dir / "ilean"
        self.olean_dir.mkdir(parents=True, exist_ok=True)
        self.ilean_dir.mkdir(parents=True, exist_ok=True)

    def get_olean(self, cache_key: str) -> Path | None:
        p = self.olean_dir / f"{cache_key}.olean"
        if p.is_file() and not p.is_symlink():
            try:
                os.utime(p, None)
            except OSError:
                pass
            return p
        return None

    def get_ilean(self, cache_key: str) -> Path | None:
        p = self.ilean_dir / f"{cache_key}.ilean"
        if p.is_file() and not p.is_symlink():
            return p
        return None

    def put_file(self, dst_dir: Path, filename: str, src: Path) -> Path:
        dst = dst_dir / filename
        if dst.is_file():
            return dst
        fd, tmp_name = tempfile.mkstemp(dir=dst_dir, prefix=".tmp-")
        os.close(fd)
        tmp_path = Path(tmp_name)
        try:
            shutil.copyfile(src, tmp_path)
            if os.name == "posix":
                os.chmod(tmp_path, 0o444)
            os.replace(tmp_path, dst)
        finally:
            tmp_path.unlink(missing_ok=True)
        return dst

    def store(self, cache_key: str, olean_src: Path, ilean_src: Path | None = None) -> None:
        self.put_file(self.olean_dir, f"{cache_key}.olean", olean_src)
        if ilean_src is not None and ilean_src.is_file():
            self.put_file(self.ilean_dir, f"{cache_key}.ilean", ilean_src)

    @staticmethod
    def link_or_copy(src: Path, dst: Path) -> None:
        dst.parent.mkdir(parents=True, exist_ok=True)
        if dst.exists() or dst.is_symlink():
            dst.unlink()
        try:
            os.link(src, dst)
        except OSError:
            shutil.copyfile(src, dst)


def build_effective_ladder(max_parallel: int, max_cpus: int | None = None) -> list[tuple[int, int]]:
    cpu_cap = max(1, max_cpus or os.cpu_count() or 4)
    job_cap = max(1, min(max_parallel, cpu_cap))
    out: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for j, t in DEFAULT_OOM_LADDER:
        eff_t = max(1, min(t, cpu_cap))
        eff_j = max(1, min(j, job_cap, max(1, cpu_cap // eff_t)))
        rung = (eff_j, eff_t)
        if rung not in seen:
            seen.add(rung)
            out.append(rung)
    if (1, 1) not in seen:
        out.append((1, 1))
    return out


def extract_lean_error_diag(combined: str, returncode: int, limit: int = 2400) -> str:
    if not combined:
        return f"lean exited with code {returncode}"
    if len(combined) <= limit:
        return combined
    lines = combined.splitlines()
    err_idx = [
        i
        for i, line in enumerate(lines)
        if any(
            k in line.lower()
            for k in (": error:", "error:", "deterministic timeout", "maximum recursion depth", "panic")
        )
    ]
    if not err_idx:
        return combined[-limit:]
    selected: list[str] = []
    seen: set[int] = set()
    used = 0
    for idx in err_idx:
        for j in range(idx, min(len(lines), idx + 6)):
            if j in seen:
                continue
            if j > idx and (": warning:" in lines[j].lower() or ": info:" in lines[j].lower()):
                break
            ln = lines[j]
            if used + len(ln) + 1 > limit:
                return "\n".join(selected) if selected else ln[:limit]
            seen.add(j)
            selected.append(ln)
            used += len(ln) + 1
    return "\n".join(selected) if selected else combined[-limit:]


def _run_process_with_rusage(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout_s: float,
    cancel_event: threading.Event | None = None,
) -> tuple[int, str, str, float, float, bool]:
    """Run subprocess on Linux and capture exact child peak RSS via os.wait4 (zero external deps)."""
    t0 = time.monotonic()
    with tempfile.TemporaryFile() as out_f, tempfile.TemporaryFile() as err_f:
        proc = subprocess.Popen(cmd, cwd=str(cwd), env=env, stdout=out_f, stderr=err_f)
        timed_out = False
        peak_rss_mb = 0.0
        returncode = -1
        deadline = t0 + timeout_s

        while True:
            if cancel_event is not None and cancel_event.is_set():
                proc.kill()
            if time.monotonic() > deadline:
                timed_out = True
                proc.kill()
            if hasattr(os, "wait4"):
                pid, status, rusage = os.wait4(proc.pid, os.WNOHANG)
                if pid == proc.pid:
                    if os.WIFEXITED(status):
                        returncode = os.WEXITSTATUS(status)
                    elif os.WIFSIGNALED(status):
                        returncode = -os.WTERMSIG(status)
                    else:
                        returncode = -1
                    # Linux ru_maxrss is in KiB
                    peak_rss_mb = float(getattr(rusage, "ru_maxrss", 0)) / 1024.0
                    proc.returncode = returncode
                    break
            else:
                rc = proc.poll()
                if rc is not None:
                    returncode = rc
                    break
            time.sleep(0.05)

        out_f.seek(0)
        err_f.seek(0)
        stdout = out_f.read().decode("utf-8", errors="replace")
        stderr = err_f.read().decode("utf-8", errors="replace")
        wall_s = time.monotonic() - t0
        return returncode, stdout, stderr, wall_s, peak_rss_mb, timed_out


def compile_workspace_dag(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    *,
    target_modules: list[str] | None = None,
    force: bool = False,
    strict_options: bool = False,
    max_parallel: int | None = None,
    per_module_timeout_s: float = 600.0,
    log_fn: Callable[[str], None] | None = None,
    cancel_event: threading.Event | None = None,
) -> DagBuildSummary:
    """Compile target modules (and their transitive workspace dependencies) in topological parallel waves."""
    t_start = time.monotonic()
    emit = log_fn or (lambda _msg: None)

    if graph.cycle:
        return DagBuildSummary(
            ok=False,
            total_modules=0,
            compiled_count=0,
            cache_hits=0,
            failed_count=1,
            wall_s=0.0,
            peak_rss_mb=0.0,
            backoff_steps=0,
            error_summary=f"Cyclic import detected: {' -> '.join(graph.cycle)}",
        )

    if target_modules:
        build_list = graph.transitive_closure(target_modules)
    else:
        build_list = list(graph.topo_order)

    if not build_list:
        return DagBuildSummary(
            ok=True,
            total_modules=0,
            compiled_count=0,
            cache_hits=0,
            failed_count=0,
            wall_s=0.0,
            peak_rss_mb=0.0,
            backoff_steps=0,
        )

    # Check unresolved imports up front before burning CPU
    missing_report: list[str] = []
    for mod in build_list:
        miss = graph.missing_deps.get(mod, [])
        if miss:
            missing_report.append(f"{mod} -> missing {', '.join(miss)}")
    if missing_report:
        msg = "Unresolved imports: " + "; ".join(missing_report[:10])
        emit(f"[ERROR] {msg}")
        return DagBuildSummary(
            ok=False,
            total_modules=len(build_list),
            compiled_count=0,
            cache_hits=0,
            failed_count=len(missing_report),
            wall_s=time.monotonic() - t_start,
            peak_rss_mb=0.0,
            backoff_steps=0,
            error_summary=msg,
        )

    cfg.ensure_dirs()
    cache = LocalArtifactCache(cfg.cache_dir)
    base_dirs = discover_base_olean_dirs(cfg.base_lean_dir, cfg.lean_bin)
    lean_path = os.pathsep.join([str(cfg.olean_dir.resolve()), *(str(d) for d in base_dirs)])

    pkg_lean_roots = {p.name: Path(p.lean_root).resolve() for p in cfg.packages}
    results: dict[str, ModuleBuildResult] = {}
    cache_hits = 0
    compiled_count = 0
    peak_rss_mb = 0.0
    backoff_steps = 0

    # Phase 1: materialize content-addressed cache hits in 0ms
    to_compile: set[str] = set()
    for mod in build_list:
        sm = graph.modules[mod]
        ck = graph.cache_keys[mod]
        rel = Path(*mod.split("."))
        out_olean = cfg.olean_dir / rel.with_suffix(".olean")
        out_ilean = cfg.olean_dir / rel.with_suffix(".ilean")
        cached_olean = None if force else cache.get_olean(ck)
        if cached_olean is not None:
            cache.link_or_copy(cached_olean, out_olean)
            cached_ilean = cache.get_ilean(ck)
            if cached_ilean is not None:
                cache.link_or_copy(cached_ilean, out_ilean)
            size = out_olean.stat().st_size
            results[mod] = ModuleBuildResult(
                module=mod,
                package=sm.package,
                cache_key=ck,
                ok=True,
                cache_hit=True,
                wall_s=0.0,
                peak_rss_mb=0.0,
                olean_bytes=size,
                olean_path=str(out_olean),
            )
            cache_hits += 1
            emit(f"[CACHE] {mod} ({size / 1024:.1f} KiB, key={ck[:12]})")
        else:
            to_compile.add(mod)

    # Phase 2: dynamic in-degree parallel compilation with adaptive OOM backoff
    if to_compile:
        in_degree: dict[str, int] = {}
        dependents: dict[str, list[str]] = {m: [] for m in to_compile}
        for mod in to_compile:
            deps = [d for d in graph.workspace_deps.get(mod, []) if d in to_compile]
            in_degree[mod] = len(deps)
            for d in deps:
                dependents[d].append(mod)

        ready = sorted(m for m, deg in in_degree.items() if deg == 0)
        eff_max_p = max_parallel if max_parallel is not None else cfg.max_parallel
        ladder = build_effective_ladder(eff_max_p)
        rung_idx = 0
        hard_error = ""

        def compile_one(
            mod: str,
            lean_threads: int,
            per_proc_mem_mb: int,
            wave_cancel: threading.Event,
        ) -> tuple[ModuleBuildResult, bool]:
            sm = graph.modules[mod]
            ck = graph.cache_keys[mod]
            rel = Path(*mod.split("."))
            out_olean = cfg.olean_dir / rel.with_suffix(".olean")
            out_ilean = cfg.olean_dir / rel.with_suffix(".ilean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            lean_root = pkg_lean_roots.get(sm.package, sm.abs_path.parent)

            env = os.environ.copy()
            env["LEAN_PATH"] = lean_path
            env["LEAN_NUM_THREADS"] = str(lean_threads)
            env["ELAN_TOOLCHAIN"] = cfg.toolchain
            toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
            env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

            cmd = [
                cfg.lean_bin,
                f"-j{lean_threads}",
                "--tstack=400000",
                f"--root={lean_root}",
            ]
            if per_proc_mem_mb > 0:
                cmd.append(f"-M{per_proc_mem_mb}")
            if strict_options:
                cmd.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
            cmd.extend(["-o", str(out_olean), "-i", str(out_ilean), str(sm.abs_path)])

            effective_cancel = wave_cancel
            rc, stdout, stderr, wall_s, rss_mb, timed_out = _run_process_with_rusage(
                cmd,
                cwd=lean_root,
                env=env,
                timeout_s=per_module_timeout_s,
                cancel_event=effective_cancel,
            )
            if wave_cancel.is_set() and rc != 0:
                out_olean.unlink(missing_ok=True)
                out_ilean.unlink(missing_ok=True)
                return (
                    ModuleBuildResult(
                        module=mod,
                        package=sm.package,
                        cache_key=ck,
                        ok=False,
                        wall_s=wall_s,
                        peak_rss_mb=rss_mb,
                        error_code="aborted",
                        diagnostic="Aborted after sibling failure or OOM backoff",
                    ),
                    False,
                )
            combined = "\n".join(s for s in (stdout.strip(), stderr.strip()) if s)
            is_oom = (rc in (-9, 137)) or (rc != 0 and bool(_OOM_TEXT_RE.search(combined)))

            if timed_out:
                out_olean.unlink(missing_ok=True)
                out_ilean.unlink(missing_ok=True)
                return (
                    ModuleBuildResult(
                        module=mod,
                        package=sm.package,
                        cache_key=ck,
                        ok=False,
                        wall_s=wall_s,
                        peak_rss_mb=rss_mb,
                        error_code="compile_timeout",
                        diagnostic=f"Timed out after {per_module_timeout_s:.0f}s",
                    ),
                    False,
                )

            if is_oom:
                out_olean.unlink(missing_ok=True)
                out_ilean.unlink(missing_ok=True)
                return (
                    ModuleBuildResult(
                        module=mod,
                        package=sm.package,
                        cache_key=ck,
                        ok=False,
                        wall_s=wall_s,
                        peak_rss_mb=rss_mb,
                        error_code="oom_killed",
                        diagnostic=extract_lean_error_diag(combined, rc),
                    ),
                    True,
                )

            if rc != 0 or not out_olean.is_file():
                out_olean.unlink(missing_ok=True)
                out_ilean.unlink(missing_ok=True)
                return (
                    ModuleBuildResult(
                        module=mod,
                        package=sm.package,
                        cache_key=ck,
                        ok=False,
                        wall_s=wall_s,
                        peak_rss_mb=rss_mb,
                        error_code="compile_error",
                        diagnostic=extract_lean_error_diag(combined, rc),
                    ),
                    False,
                )

            cache.store(ck, out_olean, out_ilean if out_ilean.is_file() else None)
            size = out_olean.stat().st_size
            return (
                ModuleBuildResult(
                    module=mod,
                    package=sm.package,
                    cache_key=ck,
                    ok=True,
                    cache_hit=False,
                    wall_s=wall_s,
                    peak_rss_mb=rss_mb,
                    olean_bytes=size,
                    olean_path=str(out_olean),
                ),
                False,
            )

        while ready and not hard_error:
            if cancel_event is not None and cancel_event.is_set():
                hard_error = "Build cancelled by user"
                break

            req_j, req_t = ladder[rung_idx]
            wave = ready[:req_j]
            ready = ready[req_j:]
            per_proc_mem = max(2048, cfg.memory_limit_mb // max(1, len(wave)))
            wave_oom_mods: list[str] = []
            wave_aborted_mods: list[str] = []
            wave_cancel = threading.Event()
            if cancel_event is not None and cancel_event.is_set():
                wave_cancel.set()

            if len(wave) == 1:
                res, is_oom = compile_one(wave[0], req_t, per_proc_mem, wave_cancel)
                wave_results = [(res, is_oom)]
            else:
                wave_results = []
                with concurrent.futures.ThreadPoolExecutor(max_workers=len(wave)) as ex:
                    futs = {ex.submit(compile_one, m, req_t, per_proc_mem, wave_cancel): m for m in wave}
                    for fut in concurrent.futures.as_completed(futs):
                        res_item = fut.result()
                        wave_results.append(res_item)
                        r_obj, r_oom = res_item
                        if not r_obj.ok and r_obj.error_code != "aborted":
                            wave_cancel.set()

            for res, is_oom in wave_results:
                peak_rss_mb = max(peak_rss_mb, res.peak_rss_mb)
                if res.ok:
                    results[res.module] = res
                    compiled_count += 1
                    emit(
                        f"[BUILD] OK {res.module} ({len(wave)}j/{req_t}t) "
                        f"wall={res.wall_s:.2f}s peak={res.peak_rss_mb:.0f}MiB "
                        f"olean={res.olean_bytes / 1024:.1f}KiB"
                    )
                    for nxt in sorted(dependents.get(res.module, [])):
                        in_degree[nxt] -= 1
                        if in_degree[nxt] == 0:
                            ready.append(nxt)
                            ready.sort()
                elif is_oom:
                    wave_oom_mods.append(res.module)
                    emit(f"[OOM] {res.module} hit memory limit at {len(wave)}j/{req_t}t (peak={res.peak_rss_mb:.0f}MiB)")
                elif res.error_code == "aborted":
                    wave_aborted_mods.append(res.module)
                else:
                    results[res.module] = res
                    hard_error = f"{res.module}: {res.error_code} — {res.diagnostic[:300]}"
                    emit(f"[FAIL] {res.module} ({res.error_code}):\n{res.diagnostic}")

            if wave_oom_mods and not hard_error:
                if rung_idx + 1 < len(ladder):
                    rung_idx += 1
                    backoff_steps += 1
                    ready = sorted(set(ready) | set(wave_oom_mods) | set(wave_aborted_mods))
                    nj, nt = ladder[rung_idx]
                    emit(f"[OOM-BACKOFF] Preserved {compiled_count} compiled modules; stepping down to {nj}j/{nt}t")
                else:
                    for m in wave_oom_mods:
                        results[m] = ModuleBuildResult(
                            module=m,
                            package=graph.modules[m].package,
                            cache_key=graph.cache_keys[m],
                            ok=False,
                            error_code="oom_killed",
                            diagnostic="Exhausted OOM backoff ladder down to 1j/1t",
                        )
                    hard_error = f"OOM exhausted on {', '.join(wave_oom_mods)}"

    failed_count = sum(1 for r in results.values() if not r.ok)
    all_ok = failed_count == 0 and len(results) == len(build_list)
    wall_s = time.monotonic() - t_start
    return DagBuildSummary(
        ok=all_ok,
        total_modules=len(build_list),
        compiled_count=compiled_count,
        cache_hits=cache_hits,
        failed_count=failed_count,
        wall_s=wall_s,
        peak_rss_mb=peak_rss_mb,
        backoff_steps=backoff_steps,
        results=results,
        error_summary="" if all_ok else (
            f"{failed_count} module(s) failed"
            if failed_count
            else "Build stopped early before completing all modules"
        ),
    )
