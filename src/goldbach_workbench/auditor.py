"""Deterministic Lean 4 auditor (0 AI by default):
- Authoritative Lean Environment full-constant transitive axiom audit (via `lean --run` with `loadExts := false`,
  covering ALL kernel constants including indented, Unicode, `private`, `instance`, and macro-generated declarations
  without executing untrusted module `initialize` blocks)
- Strict `.olean` freshness check against current transitive source fingerprints (blocks stale `.olean` audits)
- Independent kernel replay:
  - `leck` (reuses Goldbach CI `prepared.json` + baseline identity + `.wb/cache/leck` incremental store + OOM backoff)
  - `fast-lean-kernel` (passes `--allowed-axioms` + `--json` and validates structured JSON verdict)
  - `leanchecker`
- Transitive closure status computation (PROVED / CONDITIONAL / OPEN_SORRY / AXIOM_VIOLATION / STALE / UNBUILT / AUDIT_ERROR)
- Self-contained non-Mathlib audit slice with FULL definition bodies (preserving `:= ...` / `where ...` fields)
- Optional blind NL read-back (strictly disabled by default; BYO local Ollama/OpenAI-compatible endpoint)
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import secrets
import shutil
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .config import GRH_BASE_PREFIXES, WorkbenchConfig, discover_base_olean_dirs, now_iso
from .merger import WorkspaceGraph
from .scanner import DeclInfo

_LECK_OOM_RE = re.compile(
    r"std::bad_alloc|out of memory|cannot allocate memory|memory exhausted|killed by signal 9|sigkill",
    re.IGNORECASE,
)

DEFAULT_LECK_OOM_LADDER: tuple[tuple[int, int], ...] = (
    (4, 1),
    (2, 1),
    (1, 1),
)

# Lean auto-generated auxiliary suffixes that should not clutter per-declaration UI lists when clean
# (NOTE: if any of them contains `sorryAx` or a forbidden axiom, it is ALWAYS reported and fails audit!).
_AUX_SUFFIX_RE = re.compile(
    r"\.(?:proof_\d+|match_\d+|eq_\d+|_cstage\d+|_boxed|_rarg|_closed_\d+|_lam_\d+|_override|"
    r"noConfusion|noConfusionType|below|brecOn|binductionOn|casesOn|recOn|rec|mk|sizeOf_spec)$"
)

# Authoritative Lean 4 Environment full-constant axiom auditor (zero external deps).
# Runs with `importModules ... (loadExts := false)` and WITHOUT `enableInitializersExecution`,
# so untrusted module `initialize` hooks NEVER execute during audit and cannot spoof stdout.
LEAN_ENV_AUDIT_SCRIPT = """\
import Lean.Util.CollectAxioms
import Lean.Data.Json

open Lean in
abbrev AuditM := StateT Environment IO

open Lean in
instance : MonadEnv AuditM where
  getEnv := get
  modifyEnv f := modify f

open Lean in
def main (args : List String) : IO Unit := do
  let sysroot :: sentinel :: mods := args
    | throw <| IO.userError "usage: <sysroot> <sentinel> <mod>..."
  initSearchPath (System.FilePath.mk sysroot)
  let modNames := mods.map (fun s => s.splitOn "." |>.foldl Name.str Name.anonymous)
  let imports := modNames.toArray.map (fun m => { module := m : Import })
  let env ← importModules imports {} (loadExts := false)
  let env := env.setExporting false
  let mut modMap : List (String × Json) := []
  for (modStr, modName) in mods.zip modNames do
    let some modIdx := env.getModuleIdx? modName
      | throw <| IO.userError s!"module {modStr} not found in environment"
    let names := env.header.moduleData[modIdx.toNat]!.constNames
    let mut items : Array Json := #[]
    for n in names do
      let some info := env.find? n | continue
      let kindStr ← match info with
        | .axiomInfo _ => pure "axiom"
        | .thmInfo _ => pure "theorem"
        | .defnInfo _ => pure "def"
        | .opaqueInfo _ => pure "opaque"
        | .inductInfo _ => pure "inductive"
        | .ctorInfo _ | .recInfo _ | .quotInfo _ => continue
      let (axNames, _) ← ((Lean.collectAxioms n : AuditM (Array Name)).run env)
      let isPriv := isPrivateName n
      let userName := if isPriv then (privateToUserName n).toString else n.toString
      let obj := Json.mkObj [
        ("name", Json.str n.toString),
        ("user_name", Json.str userName),
        ("kind", Json.str kindStr),
        ("private", Json.bool isPriv),
        ("axioms", Json.arr (axNames.map (fun a => Json.str a.toString)))
      ]
      items := items.push obj
    modMap := modMap ++ [(modStr, Json.arr items)]
  IO.println (sentinel ++ (Json.mkObj modMap).compress)
"""


@dataclass
class DeclAuditResult:
    full_name: str
    module: str
    package: str
    kind: str
    status: str  # PROVED | SORRY | FORBIDDEN_AXIOM | MISSING_REPORT | UNBUILT | STALE
    axioms: list[str] = field(default_factory=list)
    forbidden_axioms: list[str] = field(default_factory=list)
    nat_sub_risk: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "full_name": self.full_name,
            "module": self.module,
            "package": self.package,
            "kind": self.kind,
            "status": self.status,
            "axioms": self.axioms,
            "forbidden_axioms": self.forbidden_axioms,
            "nat_sub_risk": self.nat_sub_risk,
        }


@dataclass
class ModuleAuditResult:
    module: str
    package: str
    status: str  # PROVED | CONDITIONAL | OPEN_SORRY | AXIOM_VIOLATION | STALE | UNBUILT | AUDIT_ERROR
    direct_axioms: list[str] = field(default_factory=list)
    forbidden_axioms: list[str] = field(default_factory=list)
    proved_decls: int = 0
    sorry_decls: int = 0
    violation_decls: int = 0
    total_checked_decls: int = 0
    kernel_engine: str = ""
    kernel_verdict: str = ""  # ACCEPTED | REJECTED | SKIPPED
    kernel_wall_s: float = 0.0
    kernel_detail: str = ""
    decl_results: list[DeclAuditResult] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "module": self.module,
            "package": self.package,
            "status": self.status,
            "direct_axioms": self.direct_axioms,
            "forbidden_axioms": self.forbidden_axioms,
            "proved_decls": self.proved_decls,
            "sorry_decls": self.sorry_decls,
            "violation_decls": self.violation_decls,
            "total_checked_decls": self.total_checked_decls,
            "kernel_engine": self.kernel_engine,
            "kernel_verdict": self.kernel_verdict,
            "kernel_wall_s": round(self.kernel_wall_s, 3),
            "kernel_detail": self.kernel_detail,
            "decl_results": [d.to_dict() for d in self.decl_results],
        }


@dataclass
class AuditReport:
    ok: bool
    audited_at: str
    toolchain: str
    mathlib_rev: str
    allowed_axioms: list[str]
    kernel_engine: str
    wall_s: float
    modules: dict[str, ModuleAuditResult] = field(default_factory=dict)
    summary: dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "audited_at": self.audited_at,
            "toolchain": self.toolchain,
            "mathlib_rev": self.mathlib_rev,
            "allowed_axioms": self.allowed_axioms,
            "kernel_engine": self.kernel_engine,
            "wall_s": round(self.wall_s, 3),
            "summary": self.summary,
            "modules": {k: v.to_dict() for k, v in self.modules.items()},
        }


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def _parse_json_tail(stdout: str) -> dict[str, Any] | None:
    text = (stdout or "").strip()
    if not text:
        return None
    for candidate in (text, *reversed(text.splitlines())):
        s = candidate.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                parsed = json.loads(s)
                if isinstance(parsed, dict):
                    return parsed
            except json.JSONDecodeError:
                continue
    return None


def compute_leck_baseline_identity(
    base_lean_dir: Path,
    search_paths: list[Path],
    baseline_mods: list[str],
) -> str:
    """Deterministic SHA-256 identity aligned with Goldbach CI v4 Leck baseline hashing."""
    h = hashlib.sha256()
    base_root = base_lean_dir.parent
    id_file = base_root / "BASELINE_IDENTITY"
    if id_file.is_file():
        h.update(id_file.read_text(encoding="ascii", errors="ignore").strip().encode("ascii") + b"\0")
    for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"):
        p = base_lean_dir / name
        if p.is_file():
            h.update(name.encode("utf-8") + b"\0" + p.read_bytes())
    for mod in baseline_mods:
        h.update(b"mod:" + mod.encode("utf-8") + b"\0")
    for sp in search_paths:
        try:
            rel_sp = sp.relative_to(base_root).as_posix()
        except ValueError:
            rel_sp = sp.as_posix()
        h.update(rel_sp.encode("utf-8") + b"\0")
    return h.hexdigest()


def check_olean_freshness(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    mod: str,
) -> tuple[str, str]:
    """Check whether `.wb/olean/<Mod>.olean` exists and matches current source & transitive deps.

    Returns ("FRESH" | "UNBUILT" | "STALE", detail).
    """
    sm = graph.modules[mod]
    rel = Path(*mod.split("."))
    olean_path = cfg.olean_dir / rel.with_suffix(".olean")
    if not olean_path.is_file():
        return "UNBUILT", "No compiled .olean found; run `gb-workbench build` first"

    meta_path = cfg.olean_dir / rel.with_suffix(".meta.json")
    if not meta_path.is_file():
        return "STALE", "Missing build provenance (.meta.json) for .olean; rebuild with `gb-workbench build`"
    try:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return "STALE", f"Corrupted .meta.json ({exc}); rebuild required"

    expected_fp = graph.source_fingerprints.get(mod, "")
    if meta.get("source_sha256") != sm.source_sha256:
        return "STALE", "Source file modified since last build; rebuild required before auditing"
    if expected_fp and meta.get("source_fingerprint") != expected_fp:
        return "STALE", "Upstream dependency or CI baseline changed since last build; rebuild required"
    if meta.get("base_snapshot_id") != cfg.base_snapshot_id:
        return "STALE", "Base snapshot mismatch; rebuild required"
    return "FRESH", ""


def _resolve_lean_sysroot(lean_bin: str) -> str:
    p = Path(lean_bin).resolve()
    cand = p.parent.parent
    if (cand / "lib" / "lean").is_dir():
        return str(cand)
    try:
        out = subprocess.check_output([lean_bin, "--print-prefix"], text=True, stderr=subprocess.DEVNULL, timeout=15).strip()
        if out and Path(out).is_dir():
            return str(Path(out).resolve())
    except (OSError, subprocess.SubprocessError):
        pass
    return str(cand)


def _run_env_axiom_audit_batch(
    cfg: WorkbenchConfig,
    modules: list[str],
    lean_path: str,
) -> tuple[bool, dict[str, list[dict[str, Any]]], str]:
    """Run authoritative Lean Environment full-constant axiom audit over `modules` in one `lean --run` process."""
    if not modules:
        return True, {}, ""

    cfg.ensure_dirs()
    nonce = secrets.token_hex(12)
    sentinel = f"__GB_AUDIT_{nonce}__:"
    sysroot = _resolve_lean_sysroot(cfg.lean_bin)

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["ELAN_TOOLCHAIN"] = cfg.toolchain
    toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
    env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

    with tempfile.TemporaryDirectory(dir=cfg.tmp_dir, prefix="audit-env-") as td:
        runner = Path(td) / "_AuditEnv.lean"
        runner.write_text(LEAN_ENV_AUDIT_SCRIPT, encoding="utf-8", newline="\n")
        cmd = [cfg.lean_bin, "--run", str(runner), sysroot, sentinel, *modules]
        try:
            res = subprocess.run(
                cmd,
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
                timeout=max(180, 30 * len(modules)),
            )
        except subprocess.TimeoutExpired as exc:
            return False, {}, f"Lean environment audit timed out: {exc}"

    combined = ((res.stdout or "") + "\n" + (res.stderr or "")).strip()
    if res.returncode != 0:
        return False, {}, combined[-1200:] or f"lean --run exited {res.returncode}"

    for line in reversed((res.stdout or "").splitlines()):
        if line.startswith(sentinel):
            raw_json = line[len(sentinel) :]
            try:
                parsed = json.loads(raw_json)
                if isinstance(parsed, dict):
                    return True, parsed, combined
            except json.JSONDecodeError as exc:
                return False, {}, f"Invalid JSON from Lean env auditor: {exc}"
    return False, {}, f"Missing sentinel output from Lean env auditor:\n{combined[-800:]}"


def _run_env_axiom_audit(
    cfg: WorkbenchConfig,
    modules: list[str],
    lean_path: str,
) -> tuple[dict[str, list[dict[str, Any]]], dict[str, str]]:
    """Audit all fresh modules in one fast batch, falling back to per-module isolation on batch failure."""
    ok, data, err = _run_env_axiom_audit_batch(cfg, modules, lean_path)
    if ok:
        return data, {}

    results: dict[str, list[dict[str, Any]]] = {}
    errors: dict[str, str] = {}
    for mod in modules:
        m_ok, m_data, m_err = _run_env_axiom_audit_batch(cfg, [mod], lean_path)
        if m_ok and mod in m_data:
            results[mod] = m_data[mod]
        else:
            errors[mod] = m_err or err
    return results, errors


def _build_leck_ladder(module_count: int, max_cpus: int | None = None) -> list[tuple[int, int]]:
    cpu_cap = max(1, max_cpus or os.cpu_count() or 4)
    job_cap = max(1, min(max(1, module_count), cpu_cap))
    out: list[tuple[int, int]] = []
    seen: set[tuple[int, int]] = set()
    for j, t in DEFAULT_LECK_OOM_LADDER:
        rung = (max(1, min(j, job_cap)), max(1, min(t, cpu_cap)))
        if rung not in seen:
            seen.add(rung)
            out.append(rung)
    if (1, 1) not in seen:
        out.append((1, 1))
    return out


def _run_leck_verify_batch(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    target_modules: list[str],
    base_dirs: list[Path],
    lean_path: str,
    log_fn: Callable[[str], None],
) -> dict[str, tuple[str, float, str]]:
    """Run incremental independent Rust kernel replay via `leck verify --prepared` (Goldbach CI protocol)."""
    if not target_modules:
        return {}
    if not cfg.leck_bin or not Path(cfg.leck_bin).is_file():
        return {m: ("SKIPPED", 0.0, "leck binary not configured") for m in target_modules}

    cfg.ensure_dirs()
    # Include target modules + all transitive workspace dependencies in prepared.json
    closure = graph.transitive_closure(target_modules)
    prepared_modules: list[dict[str, Any]] = []
    uses_grh = False
    for mod in closure:
        sm = graph.modules.get(mod)
        if sm is not None and any(imp.split(".", 1)[0] in GRH_BASE_PREFIXES for imp in sm.imports):
            uses_grh = True
        rel = Path(*mod.split(".")).with_suffix(".olean")
        olean = (cfg.olean_dir / rel).resolve()
        if not olean.is_file():
            continue
        parts = [olean]
        srv = Path(str(olean) + ".server")
        priv = Path(str(olean) + ".private")
        if srv.is_file() and priv.is_file():
            parts.extend([srv, priv])
        prepared_modules.append(
            {
                "name": mod,
                "path": str(olean),
                "sha256": [_sha256_file(p) for p in parts],
            }
        )

    # Align baseline discovery with Goldbach CI v4 (`Mathlib`, `ResearchSupport.Defs`, optional GRH)
    base_only_dirs = [d for d in base_dirs if (cfg.base_lean_dir.resolve() in d.resolve().parents or d.resolve() == cfg.base_lean_dir.resolve())]
    # Fall back to all non-sysroot base_dirs if layout differs
    if not base_only_dirs:
        base_only_dirs = list(base_dirs)

    baseline_mods: list[str] = []
    for cand in ("Mathlib", "ResearchSupport.Defs"):
        rel_c = Path(*cand.split(".")).with_suffix(".olean")
        if any((d / rel_c).is_file() for d in base_dirs):
            baseline_mods.append(cand)
    if uses_grh:
        for cand in ("Main", "Statements"):
            rel_c = Path(*cand.split(".")).with_suffix(".olean")
            if any((d / rel_c).is_file() for d in base_dirs):
                baseline_mods.append(cand)

    prepared_manifest: dict[str, Any] = {
        "targets": list(target_modules),
        "modules": prepared_modules,
    }
    if baseline_mods and base_only_dirs:
        prepared_manifest["baseline"] = {
            "modules": baseline_mods,
            "identity": compute_leck_baseline_identity(cfg.base_lean_dir, base_only_dirs, baseline_mods),
            "search_path": [str(d) for d in base_only_dirs],
        }

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["RUST_MIN_STACK"] = str(128 * 1024 * 1024)
    path_prefix = [str(Path(cfg.lean_bin).resolve().parent), str(Path(cfg.leck_bin).resolve().parent)]
    env["PATH"] = os.pathsep.join([*path_prefix, env.get("PATH", "")])
    if cfg.leck_worker_bin and Path(cfg.leck_worker_bin).is_file():
        env["LECK_WORKER"] = cfg.leck_worker_bin
    else:
        sibling = Path(cfg.leck_bin).resolve().parent / "leck-worker"
        if sibling.is_file():
            env["LECK_WORKER"] = str(sibling)

    ladder = _build_leck_ladder(len(target_modules))
    t_total = time.monotonic()

    with tempfile.TemporaryDirectory(dir=cfg.tmp_dir, prefix="leck-verify-") as td:
        work_dir = Path(td)
        env["TMPDIR"] = str(work_dir)
        prepared_file = work_dir / "prepared.json"
        prepared_file.write_text(json.dumps(prepared_manifest, indent=2) + "\n", encoding="utf-8")

        last_err = "leck verify did not produce a report"
        for rung_idx, (eff_j, eff_t) in enumerate(ladder):
            cmd = [
                cfg.leck_bin,
                "verify",
                "--prepared",
                str(prepared_file),
                "--artifact-dir",
                str(cfg.leck_store_dir),
                f"-j{eff_j}",
                f"-t{eff_t}",
                "--json",
            ]
            log_fn(
                f"[LECK] Running: leck verify --prepared prepared.json ({len(target_modules)} target(s), "
                f"-j{eff_j} -t{eff_t}, rung {rung_idx + 1}/{len(ladder)})"
            )
            t0 = time.monotonic()
            try:
                res = subprocess.run(
                    cmd,
                    cwd=str(work_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=max(300, 120 * len(target_modules)),
                )
            except subprocess.TimeoutExpired:
                wall = time.monotonic() - t0
                return {m: ("REJECTED", wall, "leck verify timed out") for m in target_modules}

            wall = time.monotonic() - t0
            combined = ((res.stderr or "") + "\n" + (res.stdout or "")).strip()
            is_oom = (res.returncode in (-9, 137)) or (res.returncode != 0 and bool(_LECK_OOM_RE.search(combined)))
            if is_oom:
                if rung_idx + 1 < len(ladder):
                    nj, nt = ladder[rung_idx + 1]
                    log_fn(f"[LECK] OOM at {eff_j}j/{eff_t}t; stepping down to {nj}j/{nt}t (reusing store)")
                    continue
                return {m: ("REJECTED", wall, "leck verify OOM exhausted down to 1j/1t") for m in target_modules}

            report = _parse_json_tail(res.stdout)
            if report is None:
                last_err = combined[-600:] or f"leck exited {res.returncode}"
                return {m: ("REJECTED", wall, last_err) for m in target_modules}

            overall_outcome = str(report.get("outcome") or "").lower()
            overall_reason = str(report.get("reason") or "").strip()
            mod_entries: dict[str, dict[str, Any]] = {}
            for entry in report.get("modules") or []:
                if isinstance(entry, dict) and entry.get("name"):
                    mod_entries[str(entry["name"])] = entry

            out: dict[str, tuple[str, float, str]] = {}
            for mod in target_modules:
                entry = mod_entries.get(mod)
                if entry is not None:
                    st = str(entry.get("state") or "").lower()
                    dur_s = float(entry.get("duration_ms") or 0) / 1000.0
                    reason = str(entry.get("reason") or overall_reason or "").strip()
                    if st in ("reused", "replayed") and overall_outcome == "verified" and res.returncode == 0:
                        out[mod] = ("ACCEPTED", dur_s, f"leck verified ({st}, {entry.get('duration_ms', 0)}ms)")
                    else:
                        out[mod] = ("REJECTED", dur_s or wall, reason or f"leck state={st or 'unknown'} outcome={overall_outcome}")
                else:
                    if overall_outcome == "verified" and res.returncode == 0:
                        out[mod] = ("ACCEPTED", wall / max(1, len(target_modules)), "leck verified")
                    else:
                        out[mod] = ("REJECTED", wall, overall_reason or f"leck outcome={overall_outcome} rc={res.returncode}")
            return out

    total_wall = time.monotonic() - t_total
    return {m: ("REJECTED", total_wall, last_err) for m in target_modules}


def _run_fast_lean_kernel_batch(
    cfg: WorkbenchConfig,
    modules: list[str],
    env_audit_map: dict[str, list[dict[str, Any]]],
    lean_path: str,
) -> dict[str, tuple[str, float, str]]:
    """Run independent `fast-lean-kernel` replay over `modules` in one batched invocation (avoids N×Mathlib reload).

    Uses `--check-axioms-of <decl>` for every constant declared in `modules` alongside `--allowed-axioms`,
    so Lean `Init` internal axioms (`lcErased`, `Quot.lcInv`, `sorryAx`) do not cause false rejections.
    """
    if not modules:
        return {}
    if not cfg.fast_kernel_bin or not Path(cfg.fast_kernel_bin).is_file():
        return {m: ("SKIPPED", 0.0, "fast-lean-kernel binary not configured") for m in modules}

    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
    env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

    def _invoke(mods: list[str]) -> tuple[str, float, str]:
        ts = time.monotonic()
        cmd: list[str] = [cfg.fast_kernel_bin]
        for m in mods:
            cmd.extend(["--olean", m])
        cmd.extend(["--lean-path", lean_path, "--json"])

        check_roots: list[str] = []
        seen_roots: set[str] = set()
        for m in mods:
            for item in env_audit_map.get(m, []):
                cname = str(item.get("name", ""))
                if cname and cname not in seen_roots:
                    seen_roots.add(cname)
                    check_roots.append(cname)
        if check_roots:
            cmd.extend(["--allowed-axioms", ",".join(cfg.allowed_axioms)])
            for r in check_roots:
                cmd.extend(["--check-axioms-of", r])

        try:
            res = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired:
            return "REJECTED", time.monotonic() - ts, "fast-lean-kernel timed out after 600s"

        wall = time.monotonic() - ts
        parsed = _parse_json_tail(res.stdout)
        run_obj: dict[str, Any] | None = None
        if isinstance(parsed, dict):
            runs = parsed.get("runs")
            if isinstance(runs, list) and runs and isinstance(runs[0], dict):
                run_obj = runs[0]
            else:
                run_obj = parsed

        if res.returncode == 0:
            if run_obj is not None:
                if (
                    run_obj.get("ok") is False
                    or str(run_obj.get("outcome", "")).lower() == "rejected"
                    or bool(run_obj.get("disallowed_axioms"))
                ):
                    err = str(run_obj.get("error") or json.dumps(run_obj, ensure_ascii=False)[:600])
                    return "REJECTED", wall, err
                checked = run_obj.get("constants") or run_obj.get("decls") or run_obj.get("safe_checked")
                suffix = f" ({checked} constants)" if checked is not None else ""
                return "ACCEPTED", wall, f"fast-lean-kernel verified{suffix}"
            return "ACCEPTED", wall, "fast-lean-kernel verified"

        if run_obj is not None and run_obj.get("error"):
            return "REJECTED", wall, str(run_obj["error"])[-600:]
        msg = ((res.stderr or "") + "\n" + (res.stdout or "")).strip()[-600:]
        return "REJECTED", wall, msg or f"fast-lean-kernel exited {res.returncode}"

    verdict, wall, detail = _invoke(modules)
    if verdict == "ACCEPTED" or len(modules) == 1:
        per_wall = wall / max(1, len(modules))
        return {m: (verdict, per_wall, detail) for m in modules}

    # If batched check rejected/errored across multiple modules, isolate per module for accurate attribution
    out: dict[str, tuple[str, float, str]] = {}
    for m in modules:
        out[m] = _invoke([m])
    _ = t0
    return out


def _run_independent_kernel_single(
    cfg: WorkbenchConfig,
    mod: str,
    engine: str,
    lean_path: str,
) -> tuple[str, float, str]:
    """Run optional per-module independent kernel verification (`leanchecker`)."""
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
    env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

    if engine == "leanchecker":
        if not cfg.leanchecker_bin or not Path(cfg.leanchecker_bin).is_file():
            return "SKIPPED", 0.0, "leanchecker binary not configured"
        try:
            res = subprocess.run(
                [cfg.leanchecker_bin, mod],
                env=env,
                capture_output=True,
                text=True,
                timeout=300,
            )
        except subprocess.TimeoutExpired:
            return "REJECTED", time.monotonic() - t0, "leanchecker timed out after 300s"
        wall = time.monotonic() - t0
        if res.returncode == 0:
            return "ACCEPTED", wall, "leanchecker verified"
        msg = ((res.stderr or "") + "\n" + (res.stdout or "")).strip()[-600:]
        return "REJECTED", wall, msg or f"leanchecker exited {res.returncode}"

    return "SKIPPED", 0.0, f"unknown kernel engine {engine!r}"


def _is_aux_name(name: str) -> bool:
    return bool(_AUX_SUFFIX_RE.search(name)) or "._" in name


def audit_workspace(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    *,
    target_modules: list[str] | None = None,
    kernel_engine: str = "none",  # none | leck | leanchecker | fast-lean-kernel
    log_fn: Callable[[str], None] | None = None,
) -> AuditReport:
    """Audit built modules using Lean Environment full-constant axiom audit + optional independent kernel replay."""
    t0 = time.monotonic()
    emit = log_fn or (lambda _m: None)
    allowed = set(cfg.allowed_axioms)
    base_dirs = discover_base_olean_dirs(cfg.base_lean_dir, cfg.lean_bin)
    lean_path = os.pathsep.join([str(cfg.olean_dir.resolve()), *(str(d) for d in base_dirs)])

    if target_modules is not None:
        unknown = [m for m in target_modules if m not in graph.modules]
        if unknown:
            raise KeyError(f"Unknown target module(s): {', '.join(unknown)}")
        audit_mods = graph.transitive_closure(target_modules)
    else:
        audit_mods = list(graph.topo_order)

    # Phase 1: check .olean existence & freshness against current source fingerprints
    fresh_mods: list[str] = []
    mod_results: dict[str, ModuleAuditResult] = {}
    for mod in audit_mods:
        sm = graph.modules[mod]
        fresh_state, fresh_detail = check_olean_freshness(cfg, graph, mod)
        if fresh_state != "FRESH":
            emit(f"[AUDIT] {mod}: {fresh_state} — {fresh_detail}")
            mod_results[mod] = ModuleAuditResult(
                module=mod,
                package=sm.package,
                status=fresh_state,
                kernel_engine=kernel_engine,
                kernel_verdict="SKIPPED",
                kernel_detail=fresh_detail,
            )
        else:
            fresh_mods.append(mod)

    # Phase 2: authoritative Lean Environment full-constant axiom audit (single batched invocation)
    env_audit_map, env_audit_errors = _run_env_axiom_audit(cfg, fresh_mods, lean_path)

    # Phase 3: optional independent kernel replay (`leck` and `fast-lean-kernel` run batched; `leanchecker` per module)
    kernel_outcomes: dict[str, tuple[str, float, str]] = {}
    if kernel_engine == "leck" and fresh_mods:
        kernel_outcomes = _run_leck_verify_batch(cfg, graph, fresh_mods, base_dirs, lean_path, emit)
        for mod, (kv, kw, kd) in kernel_outcomes.items():
            emit(f"[KERNEL:leck] {mod} -> {kv} ({kw:.2f}s) {kd}")
    elif kernel_engine == "fast-lean-kernel" and fresh_mods:
        kernel_outcomes = _run_fast_lean_kernel_batch(cfg, fresh_mods, env_audit_map, lean_path)
        for mod, (kv, kw, kd) in kernel_outcomes.items():
            emit(f"[KERNEL:fast-lean-kernel] {mod} -> {kv} ({kw:.2f}s) {kd}")
    elif kernel_engine == "leanchecker":
        for mod in fresh_mods:
            kv, kw, kd = _run_independent_kernel_single(cfg, mod, kernel_engine, lean_path)
            kernel_outcomes[mod] = (kv, kw, kd)
            emit(f"[KERNEL:{kernel_engine}] {mod} -> {kv} ({kw:.2f}s)")
    elif kernel_engine != "none":
        for mod in fresh_mods:
            kernel_outcomes[mod] = ("SKIPPED", 0.0, f"unknown kernel engine {kernel_engine!r}")

    # Phase 4: evaluate declarations & transitive status in topological order
    for mod in audit_mods:
        if mod in mod_results:
            continue
        sm = graph.modules[mod]
        k_verdict, k_wall, k_detail = kernel_outcomes.get(mod, ("SKIPPED", 0.0, ""))

        if mod in env_audit_errors or mod not in env_audit_map:
            err_msg = env_audit_errors.get(mod, "Module missing from Lean environment audit output")
            emit(f"[AUDIT] {mod}: AUDIT_ERROR — {err_msg[:200]}")
            mod_results[mod] = ModuleAuditResult(
                module=mod,
                package=sm.package,
                status="AUDIT_ERROR",
                kernel_engine=kernel_engine,
                kernel_verdict=k_verdict,
                kernel_wall_s=k_wall,
                kernel_detail=k_detail or err_msg[-500:],
            )
            continue

        env_entries = env_audit_map[mod]
        # Index env entries by exact name and user_name (keeping lists to avoid silent shadowing)
        by_exact: dict[str, dict[str, Any]] = {}
        by_user: dict[str, list[dict[str, Any]]] = {}
        for item in env_entries:
            cname = str(item.get("name", ""))
            uname = str(item.get("user_name", cname))
            if cname:
                by_exact[cname] = item
                by_user.setdefault(uname, []).append(item)

        all_axioms: set[str] = set()
        all_forbidden: set[str] = set()
        decl_res_list: list[DeclAuditResult] = []
        proved_cnt = 0
        sorry_cnt = 0
        viol_cnt = 0
        missing_cnt = 0
        matched_env_names: set[str] = set()

        def _classify_axioms(ax_set: set[str], kind: str, const_name: str) -> tuple[str, list[str]]:
            extra = sorted(ax_set - allowed)
            if kind == "axiom" and const_name not in allowed:
                if const_name not in extra:
                    extra = sorted(set(extra) | {const_name})
            if "sorryAx" in ax_set:
                return "SORRY", extra
            if extra:
                return "FORBIDDEN_AXIOM", extra
            return "PROVED", []

        # 4a. Match scanned declarations against authoritative Lean Environment constants
        auditable_kinds = {"theorem", "lemma", "def", "abbrev", "axiom", "opaque"}
        for d in sm.declarations:
            if d.kind not in auditable_kinds:
                continue
            item: dict[str, Any] | None = by_exact.get(d.full_name)
            if item is None:
                cands = by_user.get(d.full_name, [])
                if len(cands) == 1:
                    item = cands[0]
                elif len(cands) > 1:
                    # Match visibility if ambiguous between public & private
                    want_priv = d.visibility == "private"
                    vis_match = [c for c in cands if bool(c.get("private")) == want_priv]
                    if len(vis_match) == 1:
                        item = vis_match[0]
            if item is None:
                missing_cnt += 1
                decl_res_list.append(
                    DeclAuditResult(
                        full_name=d.full_name,
                        module=mod,
                        package=sm.package,
                        kind=d.kind,
                        status="MISSING_REPORT",
                        nat_sub_risk=d.nat_sub_risk,
                    )
                )
                continue

            cname = str(item.get("name", d.full_name))
            matched_env_names.add(cname)
            ax_set = {str(a) for a in (item.get("axioms") or []) if str(a)}
            all_axioms |= ax_set
            status, extra = _classify_axioms(ax_set, str(item.get("kind", d.kind)), cname)
            if status == "SORRY":
                sorry_cnt += 1
                all_forbidden |= (set(extra) | {"sorryAx"})
            elif status == "FORBIDDEN_AXIOM":
                viol_cnt += 1
                all_forbidden |= set(extra)
            else:
                proved_cnt += 1

            decl_res_list.append(
                DeclAuditResult(
                    full_name=d.full_name,
                    module=mod,
                    package=sm.package,
                    kind=d.kind,
                    status=status,
                    axioms=sorted(ax_set),
                    forbidden_axioms=extra,
                    nat_sub_risk=d.nat_sub_risk,
                )
            )

        # 4b. Audit ALL remaining constants actually present in the `.olean` Environment
        # (catches indented/Unicode/macro-generated/private/instance declarations missed by source scanner!)
        for item in env_entries:
            cname = str(item.get("name", ""))
            if not cname or cname in matched_env_names:
                continue
            ekind = str(item.get("kind", "def"))
            ax_set = {str(a) for a in (item.get("axioms") or []) if str(a)}
            status, extra = _classify_axioms(ax_set, ekind, cname)
            is_problem = status in ("SORRY", "FORBIDDEN_AXIOM")
            if _is_aux_name(cname) and not is_problem:
                continue

            all_axioms |= ax_set
            if status == "SORRY":
                sorry_cnt += 1
                all_forbidden |= (set(extra) | {"sorryAx"})
            elif status == "FORBIDDEN_AXIOM":
                viol_cnt += 1
                all_forbidden |= set(extra)
            else:
                proved_cnt += 1

            uname = str(item.get("user_name", cname))
            display_name = uname if not bool(item.get("private")) else f"{uname} [private]"
            decl_res_list.append(
                DeclAuditResult(
                    full_name=display_name,
                    module=mod,
                    package=sm.package,
                    kind=ekind,
                    status=status,
                    axioms=sorted(ax_set),
                    forbidden_axioms=extra,
                    nat_sub_risk=False,
                )
            )

        # 4c. Enforce error-level static flags (bidi/invisible chars, native_decide/reduce, custom_axiom)
        error_static_flags = [f for f in sm.static_flags if f.severity == "error"]
        for fl in error_static_flags:
            all_forbidden.add(f"static:{fl.code}")

        dep_statuses = [mod_results[d].status for d in graph.workspace_deps.get(mod, []) if d in mod_results]

        if k_verdict == "REJECTED" or viol_cnt > 0 or bool(error_static_flags):
            m_status = "AXIOM_VIOLATION"
        elif missing_cnt > 0:
            m_status = "AUDIT_ERROR"
        elif any(st in ("AXIOM_VIOLATION", "AUDIT_ERROR") for st in dep_statuses):
            m_status = "AXIOM_VIOLATION"
        elif any(st in ("UNBUILT", "STALE") for st in dep_statuses):
            m_status = "STALE"
        elif sorry_cnt > 0 or sm.has_sorry:
            if sm.has_sorry:
                m_status = "OPEN_SORRY"
            else:
                m_status = "CONDITIONAL"
        elif any(st in ("OPEN_SORRY", "CONDITIONAL") for st in dep_statuses):
            m_status = "CONDITIONAL"
        else:
            m_status = "PROVED"

        emit(
            f"[AUDIT] {mod}: {m_status} "
            f"(proved={proved_cnt}, sorry={sorry_cnt}, violations={viol_cnt}, missing={missing_cnt})"
        )
        mod_results[mod] = ModuleAuditResult(
            module=mod,
            package=sm.package,
            status=m_status,
            direct_axioms=sorted(all_axioms),
            forbidden_axioms=sorted(all_forbidden),
            proved_decls=proved_cnt,
            sorry_decls=sorry_cnt,
            violation_decls=viol_cnt,
            total_checked_decls=len(decl_res_list),
            kernel_engine=kernel_engine,
            kernel_verdict=k_verdict,
            kernel_wall_s=k_wall,
            kernel_detail=k_detail,
            decl_results=decl_res_list,
        )

    counts = {
        "total_modules": len(mod_results),
        "proved": sum(1 for m in mod_results.values() if m.status == "PROVED"),
        "conditional": sum(1 for m in mod_results.values() if m.status == "CONDITIONAL"),
        "open_sorry": sum(1 for m in mod_results.values() if m.status == "OPEN_SORRY"),
        "axiom_violation": sum(1 for m in mod_results.values() if m.status == "AXIOM_VIOLATION"),
        "stale": sum(1 for m in mod_results.values() if m.status == "STALE"),
        "unbuilt": sum(1 for m in mod_results.values() if m.status == "UNBUILT"),
        "audit_error": sum(1 for m in mod_results.values() if m.status == "AUDIT_ERROR"),
    }
    all_clean = (
        counts["axiom_violation"] == 0
        and counts["audit_error"] == 0
        and counts["unbuilt"] == 0
        and counts["stale"] == 0
        and counts["open_sorry"] == 0
        and counts["conditional"] == 0
    )

    report = AuditReport(
        ok=all_clean,
        audited_at=now_iso(),
        toolchain=cfg.toolchain,
        mathlib_rev=cfg.mathlib_rev,
        allowed_axioms=list(cfg.allowed_axioms),
        kernel_engine=kernel_engine,
        wall_s=time.monotonic() - t0,
        modules=mod_results,
        summary=counts,
    )
    # Persist latest report snapshot atomically for offline B-end review
    cfg.reports_dir.mkdir(parents=True, exist_ok=True)
    report_file = cfg.reports_dir / "latest_audit.json"
    fd, tmp_name = tempfile.mkstemp(dir=cfg.reports_dir, prefix=".audit-", suffix=".tmp")
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(json.dumps(report.to_dict(), indent=2, ensure_ascii=False) + "\n")
        os.replace(tmp_path, report_file)
    finally:
        tmp_path.unlink(missing_ok=True)
    return report


def build_self_contained_audit_slice(
    graph: WorkspaceGraph,
    target_module: str,
    target_decl: str | None = None,
) -> dict[str, Any]:
    """Deterministic workspace audit slice (0 AI): exposes FULL source bodies of custom defs/axioms in closure."""
    if target_module not in graph.modules:
        raise KeyError(f"Module {target_module!r} not found in workspace")
    closure = graph.transitive_closure([target_module])
    custom_defs: list[dict[str, Any]] = []
    custom_axioms: list[dict[str, Any]] = []
    target_decls: list[dict[str, Any]] = []
    static_flags: list[dict[str, Any]] = []
    base_imports_set: set[str] = set()

    for mod in closure:
        sm = graph.modules[mod]
        for bimp in graph.base_deps.get(mod, []):
            base_imports_set.add(bimp)
        for f in sm.static_flags:
            static_flags.append({"module": mod, **f.to_dict()})
        for d in sm.declarations:
            if mod == target_module and (target_decl is None or d.full_name == target_decl or d.short_name == target_decl):
                target_decls.append(d.to_dict())
            if d.kind in ("def", "abbrev", "structure", "class", "inductive", "opaque"):
                custom_defs.append(d.to_dict())
            elif d.kind == "axiom":
                custom_axioms.append(d.to_dict())

    non_stdlib_base_imports = sorted(
        imp
        for imp in base_imports_set
        if imp.split(".", 1)[0] not in ("Init", "Std", "Lean", "Batteries", "Aesop", "Qq", "Mathlib")
    )

    return {
        "module": target_module,
        "package": graph.modules[target_module].package,
        "slice_scope": "transitive_workspace_module_closure",
        "transitive_workspace_modules": [
            {
                "module": m,
                "package": graph.modules[m].package,
                "sha256": graph.modules[m].source_sha256,
                "has_sorry": graph.modules[m].has_sorry,
            }
            for m in closure
        ],
        "base_imports": sorted(base_imports_set),
        "non_mathlib_base_imports": non_stdlib_base_imports,
        "target_declarations": target_decls,
        "custom_non_mathlib_definitions": custom_defs,
        "custom_axioms": custom_axioms,
        "static_flags": static_flags,
    }


def run_optional_blind_readback(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    target_module: str,
    target_decl: str,
) -> dict[str, Any]:
    """Optional blind NL read-back using user-configured local Ollama / OpenAI-compatible endpoint.

    Strictly blind: passes ONLY the Lean declaration signature and FULL custom definition bodies
    from the workspace transitive closure — NEVER any original paper text.
    """
    if not cfg.readback.enabled or not cfg.readback.endpoint or not cfg.readback.model:
        return {
            "ok": False,
            "error": (
                "Blind read-back is disabled by default (0-AI mode). "
                "Configure `.wb/workbench.json -> readback` with your own local Ollama or OpenAI-compatible endpoint to enable."
            ),
        }
    if not cfg.readback.endpoint.startswith(("http://", "https://")):
        return {"ok": False, "error": "Read-back endpoint must use http:// or https://"}

    audit_slice = build_self_contained_audit_slice(graph, target_module, target_decl)
    if not audit_slice["target_declarations"]:
        return {"ok": False, "error": f"Declaration {target_decl!r} not found in {target_module!r}"}

    decl_obj = audit_slice["target_declarations"][0]
    defs_chunks: list[str] = []
    used_chars = 0
    max_def_chars = 24000
    omitted_defs = 0
    for d in audit_slice["custom_non_mathlib_definitions"]:
        src_block = (d.get("body") or d.get("signature") or "").strip()
        chunk = f"-- [{d['module']}:{d['line']}]\n{src_block}"
        if used_chars + len(chunk) > max_def_chars and defs_chunks:
            omitted_defs += 1
            continue
        defs_chunks.append(chunk)
        used_chars += len(chunk) + 2
    defs_text = "\n\n".join(defs_chunks)
    if omitted_defs:
        defs_text += f"\n\n-- ... ({omitted_defs} additional definitions omitted due to prompt size budget)"

    extra_base = audit_slice.get("non_mathlib_base_imports") or []
    base_note = (
        f"\nNote: this module also imports precompiled base foundation modules outside Mathlib: {', '.join(extra_base)}.\n"
        if extra_base
        else ""
    )

    prompt = (
        "You are a blind Lean 4 mathematical auditor. You have NO access to any original paper.\n"
        "Translate the Lean 4 declaration below literally into precise natural-language mathematics (Chinese + LaTeX),\n"
        "making ALL binders, implicit/explicit hypotheses, and custom definitions (including their RHS bodies) explicit.\n"
        "Then list any potential vacuity (e.g. trivial `:= True` definitions), missing hypotheses, Nat truncated subtraction, or division-by-zero risks.\n"
        f"{base_note}\n"
        f"Target declaration ({decl_obj['full_name']} in {target_module}):\n```lean\n{decl_obj['signature']}\n```\n\n"
        f"Custom definitions in workspace transitive closure (full source bodies):\n```lean\n{defs_text or '-- (none in workspace closure)'}\n```\n"
    )

    body = json.dumps(
        {
            "model": cfg.readback.model,
            "temperature": 0.0,
            "messages": [
                {"role": "system", "content": "Strict blind Lean 4 semantic faithfulness auditor."},
                {"role": "user", "content": prompt},
            ],
        }
    ).encode("utf-8")

    headers = {"Content-Type": "application/json"}
    if cfg.readback.api_key_env:
        key = os.environ.get(cfg.readback.api_key_env, "")
        if key:
            headers["Authorization"] = f"Bearer {key}"

    req = urllib.request.Request(cfg.readback.endpoint, data=body, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=cfg.readback.timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        content = data["choices"][0]["message"]["content"]
        return {"ok": True, "declaration": decl_obj["full_name"], "readback": content, "model": cfg.readback.model}
    except (urllib.error.URLError, KeyError, IndexError, json.JSONDecodeError, OSError) as exc:
        return {"ok": False, "error": f"Read-back request failed: {exc}"}
