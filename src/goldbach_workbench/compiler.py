"""Pure-Lean dynamic in-degree parallel DAG compiler with content-addressed cache & AIMD OOM backoff.

Designed for non-root Linux workstations and WSL2: zero Docker, zero systemd requirement,
zero pip dependencies. Uses Linux `os.wait4` for accurate child peak RSS measurement and
atomic per-module artifact publishing with provenance `.meta.json`.
"""
from __future__ import annotations

import concurrent.futures
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .config import WorkbenchConfig, discover_base_olean_dirs, now_iso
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
    stepup_steps: int = 0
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
            "stepup_steps": self.stepup_steps,
            "error_summary": self.error_summary,
            "results": {k: v.to_dict() for k, v in self.results.items()},
        }


class LocalArtifactCache:
    """Content-addressed .olean (+ optional .server/.private/.ilean) cache with atomic writes & 0ms hardlinks."""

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

    def get_olean_part(self, cache_key: str, ext: str) -> Path | None:
        p = self.olean_dir / f"{cache_key}.olean.{ext}"
        if p.is_file() and not p.is_symlink():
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
        for ext in ("server", "private"):
            part = Path(str(olean_src) + f".{ext}")
            if part.is_file():
                self.put_file(self.olean_dir, f"{cache_key}.olean.{ext}", part)
        if ilean_src is not None and ilean_src.is_file():
            self.put_file(self.ilean_dir, f"{cache_key}.ilean", ilean_src)

    @staticmethod
    def link_or_copy(src: Path, dst: Path) -> None:
        dst.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(dir=dst.parent, prefix=".link-")
        os.close(fd)
        tmp_path = Path(tmp_name)
        tmp_path.unlink(missing_ok=True)
        try:
            try:
                os.link(src, tmp_path)
            except OSError:
                shutil.copyfile(src, tmp_path)
            os.replace(tmp_path, dst)
        finally:
            tmp_path.unlink(missing_ok=True)


def _write_olean_meta(
    out_olean: Path,
    *,
    module: str,
    source_sha256: str,
    source_fingerprint: str,
    cache_key: str,
    strict_options: bool,
    base_snapshot_id: str,
    toolchain: str,
) -> None:
    meta_path = out_olean.with_suffix(".meta.json")
    meta_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "module": module,
        "source_sha256": source_sha256,
        "source_fingerprint": source_fingerprint,
        "cache_key": cache_key,
        "strict_options": strict_options,
        "base_snapshot_id": base_snapshot_id,
        "toolchain": toolchain,
        "built_at": now_iso(),
    }
    fd, tmp_name = tempfile.mkstemp(dir=meta_path.parent, prefix=".meta-", suffix=".tmp")
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(json.dumps(payload, indent=2) + "\n")
        os.replace(tmp_path, meta_path)
    finally:
        tmp_path.unlink(missing_ok=True)


def build_effective_ladder(
    max_parallel: int,
    max_cpus: int | None = None,
    memory_limit_mb: int | None = None,
) -> list[tuple[int, int]]:
    cpu_cap = max(1, max_cpus or os.cpu_count() or 4)
    mem_cap_jobs = max(1, memory_limit_mb // 6144) if (memory_limit_mb and memory_limit_mb > 0) else cpu_cap
    job_cap = max(1, min(max_parallel, cpu_cap, mem_cap_jobs))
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


def _kill_proc_group(proc: subprocess.Popen[Any]) -> None:
    if os.name == "posix":
        try:
            os.killpg(proc.pid, signal.SIGKILL)
            return
        except OSError:
            pass
    try:
        proc.kill()
    except OSError:
        pass


def _run_process_with_rusage(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout_s: float,
    cancel_events: tuple[threading.Event, ...] = (),
) -> tuple[int, str, str, float, float, bool, bool]:
    """Run subprocess on Linux and capture exact child peak RSS via os.wait4 (zero external deps)."""
    t0 = time.monotonic()
    with tempfile.TemporaryFile() as out_f, tempfile.TemporaryFile() as err_f:
        proc = subprocess.Popen(
            cmd,
            cwd=str(cwd),
            env=env,
            stdout=out_f,
            stderr=err_f,
            start_new_session=(os.name == "posix"),
        )
        timed_out = False
        cancelled = False
        killed_once = False
        peak_rss_mb = 0.0
        returncode = -1
        deadline = t0 + timeout_s

        while True:
            if not killed_once:
                if any(ev.is_set() for ev in cancel_events):
                    cancelled = True
                    killed_once = True
                    _kill_proc_group(proc)
                elif time.monotonic() > deadline:
                    timed_out = True
                    killed_once = True
                    _kill_proc_group(proc)

            if hasattr(os, "wait4"):
                try:
                    pid, status, rusage = os.wait4(proc.pid, os.WNOHANG)
                except ChildProcessError:
                    returncode = proc.poll() if proc.returncode is not None else -1
                    break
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
        return returncode, stdout, stderr, wall_s, peak_rss_mb, timed_out, cancelled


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
    """Compile target modules (and transitive workspace deps) via dynamic in-degree parallel DAG scheduler."""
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

    if graph.collisions:
        msg = "Duplicate module collision across packages: " + "; ".join(graph.collisions[:8])
        emit(f"[ERROR] {msg}")
        return DagBuildSummary(
            ok=False,
            total_modules=0,
            compiled_count=0,
            cache_hits=0,
            failed_count=len(graph.collisions),
            wall_s=0.0,
            peak_rss_mb=0.0,
            backoff_steps=0,
            error_summary=msg,
        )

    if target_modules is not None:
        unknown = [m for m in target_modules if m not in graph.modules]
        if unknown:
            msg = f"Unknown target module(s): {', '.join(unknown)}"
            emit(f"[ERROR] {msg}")
            return DagBuildSummary(
                ok=False,
                total_modules=0,
                compiled_count=0,
                cache_hits=0,
                failed_count=len(unknown),
                wall_s=0.0,
                peak_rss_mb=0.0,
                backoff_steps=0,
                error_summary=msg,
            )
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

    # Parameterize content-addressed cache keys by `strict_options` so non-strict artifacts never poison strict builds
    mode_cache_keys = graph.compute_cache_keys(
        cfg.base_snapshot_id,
        cfg.toolchain,
        strict_options=strict_options,
    )

    pkg_lean_roots = {p.name: Path(p.lean_root).resolve() for p in cfg.packages}
    results: dict[str, ModuleBuildResult] = {}
    cache_hits = 0
    compiled_count = 0
    peak_rss_mb = 0.0
    backoff_steps = 0
    stepup_steps = 0

    # Phase 1: materialize content-addressed cache hits in 0ms (with atomic links + provenance .meta.json)
    to_compile: set[str] = set()
    for mod in build_list:
        sm = graph.modules[mod]
        ck = mode_cache_keys[mod]
        fp = graph.source_fingerprints.get(mod, "")
        rel = Path(*mod.split("."))
        out_olean = cfg.olean_dir / rel.with_suffix(".olean")
        out_ilean = cfg.olean_dir / rel.with_suffix(".ilean")
        cached_olean = None if force else cache.get_olean(ck)
        if cached_olean is not None:
            cache.link_or_copy(cached_olean, out_olean)
            for ext in ("server", "private"):
                part_dst = Path(str(out_olean) + f".{ext}")
                cached_part = cache.get_olean_part(ck, ext)
                if cached_part is not None:
                    cache.link_or_copy(cached_part, part_dst)
                else:
                    part_dst.unlink(missing_ok=True)
            cached_ilean = cache.get_ilean(ck)
            if cached_ilean is not None:
                cache.link_or_copy(cached_ilean, out_ilean)
            _write_olean_meta(
                out_olean,
                module=mod,
                source_sha256=sm.source_sha256,
                source_fingerprint=fp,
                cache_key=ck,
                strict_options=strict_options,
                base_snapshot_id=cfg.base_snapshot_id,
                toolchain=cfg.toolchain,
            )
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

    # Phase 2: true dynamic in-degree parallel compilation with AIMD OOM backoff & step-up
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
        mem_cap_arg = None if max_parallel is not None else cfg.memory_limit_mb
        ladder = build_effective_ladder(eff_max_p, memory_limit_mb=mem_cap_arg)
        rung_idx = 0
        hard_error = ""

        def compile_one(
            mod: str,
            lean_threads: int,
            per_proc_mem_mb: int,
            step_cancel: threading.Event,
        ) -> tuple[ModuleBuildResult, bool]:
            sm = graph.modules[mod]
            ck = mode_cache_keys[mod]
            fp = graph.source_fingerprints.get(mod, "")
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

            ev_list = (step_cancel, cancel_event) if cancel_event is not None else (step_cancel,)

            with tempfile.TemporaryDirectory(dir=out_olean.parent, prefix=".build-") as btmp:
                btmp_dir = Path(btmp)
                tmp_olean = btmp_dir / out_olean.name
                tmp_ilean = btmp_dir / out_ilean.name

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
                cmd.extend(["-o", str(tmp_olean), "-i", str(tmp_ilean), str(sm.abs_path)])

                rc, stdout, stderr, wall_s, rss_mb, timed_out, was_cancelled = _run_process_with_rusage(
                    cmd,
                    cwd=lean_root,
                    env=env,
                    timeout_s=per_module_timeout_s,
                    cancel_events=ev_list,
                )

                if cancel_event is not None and cancel_event.is_set() and rc != 0:
                    return (
                        ModuleBuildResult(
                            module=mod,
                            package=sm.package,
                            cache_key=ck,
                            ok=False,
                            wall_s=wall_s,
                            peak_rss_mb=rss_mb,
                            error_code="cancelled",
                            diagnostic="Build cancelled by user",
                        ),
                        False,
                    )

                if (was_cancelled or step_cancel.is_set()) and rc != 0:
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

                if rc != 0 or not tmp_olean.is_file():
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

                # Atomically publish compiled artifacts from temp dir into .wb/olean
                for ext in ("server", "private"):
                    tmp_part = Path(str(tmp_olean) + f".{ext}")
                    dst_part = Path(str(out_olean) + f".{ext}")
                    if tmp_part.is_file():
                        os.replace(tmp_part, dst_part)
                    else:
                        dst_part.unlink(missing_ok=True)
                os.replace(tmp_olean, out_olean)
                if tmp_ilean.is_file():
                    os.replace(tmp_ilean, out_ilean)

                cache.store(ck, out_olean, out_ilean if out_ilean.is_file() else None)
                _write_olean_meta(
                    out_olean,
                    module=mod,
                    source_sha256=sm.source_sha256,
                    source_fingerprint=fp,
                    cache_key=ck,
                    strict_options=strict_options,
                    base_snapshot_id=cfg.base_snapshot_id,
                    toolchain=cfg.toolchain,
                )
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
            remaining_unbuilt = len(to_compile) - compiled_count
            eff_j = max(1, min(req_j, remaining_unbuilt))
            # Never starve Lean below 4 GiB when total budget >= 4 GiB
            per_proc_mem = max(min(4096, cfg.memory_limit_mb), cfg.memory_limit_mb // max(1, eff_j))
            step_cancel = threading.Event()
            step_oom_mods: list[str] = []
            step_aborted_mods: list[str] = []
            step_up_pending = False

            with concurrent.futures.ThreadPoolExecutor(max_workers=eff_j) as ex:
                in_flight: dict[concurrent.futures.Future[tuple[ModuleBuildResult, bool]], str] = {}

                def _drain_completed(done_futs: set[concurrent.futures.Future[tuple[ModuleBuildResult, bool]]]) -> None:
                    nonlocal compiled_count, peak_rss_mb, hard_error, step_up_pending
                    for fut in done_futs:
                        in_flight.pop(fut, None)
                        res, is_oom = fut.result()
                        peak_rss_mb = max(peak_rss_mb, res.peak_rss_mb)
                        if res.ok:
                            results[res.module] = res
                            compiled_count += 1
                            emit(
                                f"[BUILD] OK {res.module} ({eff_j}j/{req_t}t) "
                                f"wall={res.wall_s:.2f}s peak={res.peak_rss_mb:.0f}MiB "
                                f"olean={res.olean_bytes / 1024:.1f}KiB"
                            )
                            for nxt in sorted(dependents.get(res.module, [])):
                                in_degree[nxt] -= 1
                                if in_degree[nxt] == 0:
                                    ready.append(nxt)
                                    ready.sort()
                            if rung_idx > 0:
                                step_up_pending = True
                        elif is_oom:
                            step_oom_mods.append(res.module)
                            emit(f"[OOM] {res.module} hit memory limit at {eff_j}j/{req_t}t (peak={res.peak_rss_mb:.0f}MiB)")
                            step_cancel.set()
                        elif res.error_code == "aborted":
                            step_aborted_mods.append(res.module)
                        else:
                            results[res.module] = res
                            hard_error = f"{res.module}: {res.error_code} — {res.diagnostic[:300]}"
                            emit(f"[FAIL] {res.module} ({res.error_code}):\n{res.diagnostic}")
                            step_cancel.set()

                while ((ready and not step_up_pending) or in_flight) and not hard_error and not step_oom_mods:
                    if cancel_event is not None and cancel_event.is_set():
                        hard_error = "Build cancelled by user"
                        step_cancel.set()
                        break
                    while (
                        ready
                        and not step_up_pending
                        and len(in_flight) < eff_j
                        and not hard_error
                        and not step_oom_mods
                    ):
                        mod = ready.pop(0)
                        fut = ex.submit(compile_one, mod, req_t, per_proc_mem, step_cancel)
                        in_flight[fut] = mod
                    if not in_flight:
                        break
                    done_set, _ = concurrent.futures.wait(
                        in_flight.keys(),
                        return_when=concurrent.futures.FIRST_COMPLETED,
                    )
                    _drain_completed(done_set)

                # Cleanly drain any remaining in-flight tasks (preserving any that finished OK before kill)
                if in_flight:
                    if hard_error or step_oom_mods:
                        step_cancel.set()
                    done_rest, _ = concurrent.futures.wait(in_flight.keys())
                    _drain_completed(done_rest)

            if step_oom_mods and not hard_error:
                if rung_idx + 1 < len(ladder):
                    rung_idx += 1
                    backoff_steps += 1
                    ready = sorted(set(ready) | set(step_oom_mods) | set(step_aborted_mods))
                    nj, nt = ladder[rung_idx]
                    emit(f"[OOM-BACKOFF] Preserved {compiled_count} compiled modules; stepping down to {nj}j/{nt}t")
                else:
                    for m in step_oom_mods:
                        results[m] = ModuleBuildResult(
                            module=m,
                            package=graph.modules[m].package,
                            cache_key=mode_cache_keys[m],
                            ok=False,
                            error_code="oom_killed",
                            diagnostic="Exhausted OOM backoff ladder down to 1j/1t",
                        )
                    hard_error = f"OOM exhausted on {', '.join(step_oom_mods)}"
            elif step_up_pending and ready and rung_idx > 0 and not hard_error:
                rung_idx -= 1
                stepup_steps += 1
                nj, nt = ladder[rung_idx]
                emit(f"[OOM-STEPUP] Step succeeded at {eff_j}j/{req_t}t; stepping up to {nj}j/{nt}t")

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
        stepup_steps=stepup_steps,
        results=results,
        error_summary="" if all_ok else (
            hard_error
            if "hard_error" in locals() and hard_error
            else (
                f"{failed_count} module(s) failed"
                if failed_count
                else "Build stopped early before completing all modules"
            )
        ),
    )
