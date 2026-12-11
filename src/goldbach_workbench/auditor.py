"""Deterministic Lean 4 auditor (0 AI by default):
- Authoritative `#print axioms` transitive axiom audit
- Optional independent kernel replay (`leanchecker` / `fast-lean-kernel`)
- Transitive closure status computation (PROVED / CONDITIONAL / OPEN_SORRY / AXIOM_VIOLATION)
- Self-contained non-Mathlib audit slice generator
- Optional blind NL read-back (strictly disabled by default; BYO local Ollama/OpenAI-compatible endpoint)
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import time
import urllib.error
import urllib.request
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .config import WorkbenchConfig, discover_base_olean_dirs, now_iso
from .merger import WorkspaceGraph
from .scanner import DeclInfo

AXIOMS_LIST_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
AXIOMS_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


@dataclass
class DeclAuditResult:
    full_name: str
    module: str
    package: str
    kind: str
    status: str  # PROVED | SORRY | FORBIDDEN_AXIOM | MISSING_REPORT | UNBUILT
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
    status: str  # PROVED | CONDITIONAL | OPEN_SORRY | AXIOM_VIOLATION | UNBUILT | AUDIT_ERROR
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


def _auditable_decls(decls: list[DeclInfo]) -> list[DeclInfo]:
    """Select public non-private declarations that support `#print axioms`."""
    return [
        d
        for d in decls
        if d.visibility != "private" and d.kind in ("theorem", "lemma", "def", "abbrev", "axiom", "opaque")
    ]


def _run_print_axioms_for_module(
    cfg: WorkbenchConfig,
    mod: str,
    decls: list[DeclInfo],
    lean_path: str,
) -> tuple[bool, dict[str, set[str]], str]:
    """Run `#print axioms` on compiled .olean for one module's public declarations."""
    if not decls:
        return True, {}, ""

    audit_file = cfg.tmp_dir / f"_audit_{mod.replace('.', '_')}.lean"
    lines = [f"import {mod}", ""]
    for d in decls:
        lines.append(f"#print axioms {d.full_name}")
    audit_file.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["ELAN_TOOLCHAIN"] = cfg.toolchain
    toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
    env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

    try:
        res = subprocess.run(
            [cfg.lean_bin, "-R", str(cfg.tmp_dir), str(audit_file)],
            cwd=str(cfg.tmp_dir),
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
        )
    finally:
        audit_file.unlink(missing_ok=True)

    found: dict[str, set[str]] = {}
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    for m in AXIOMS_LIST_RE.finditer(combined):
        found[m.group(1).strip()] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m0 in AXIOMS_NONE_RE.finditer(combined):
        found[m0.group(1).strip()] = set()

    # Note: if a single declaration name failed static resolution (e.g. inside unusual macro/open scope),
    # we still parse every valid `#print axioms` output line returned by Lean.
    return (res.returncode == 0 or bool(found)), found, combined


def _run_independent_kernel(
    cfg: WorkbenchConfig,
    mod: str,
    engine: str,
    lean_path: str,
) -> tuple[str, float, str]:
    """Run optional independent kernel verification (`leanchecker` or `fast-lean-kernel`)."""
    t0 = time.monotonic()
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
    env["PATH"] = toolchain_bin + os.pathsep + env.get("PATH", "")

    if engine == "leanchecker":
        if not cfg.leanchecker_bin:
            return "SKIPPED", 0.0, "leanchecker binary not configured"
        res = subprocess.run(
            [cfg.leanchecker_bin, mod],
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
        wall = time.monotonic() - t0
        if res.returncode == 0:
            return "ACCEPTED", wall, "leanchecker verified"
        msg = ((res.stderr or "") + "\n" + (res.stdout or "")).strip()[-600:]
        return "REJECTED", wall, msg or f"leanchecker exited {res.returncode}"

    if engine == "fast-lean-kernel":
        if not cfg.fast_kernel_bin:
            return "SKIPPED", 0.0, "fast-lean-kernel binary not configured"
        res = subprocess.run(
            [cfg.fast_kernel_bin, "--olean", mod, "--lean-path", lean_path, "--json"],
            env=env,
            capture_output=True,
            text=True,
            timeout=300,
        )
        wall = time.monotonic() - t0
        if res.returncode == 0:
            return "ACCEPTED", wall, "fast-lean-kernel verified"
        msg = ((res.stderr or "") + "\n" + (res.stdout or "")).strip()[-600:]
        return "REJECTED", wall, msg or f"fast-lean-kernel exited {res.returncode}"

    return "SKIPPED", 0.0, f"unknown kernel engine {engine!r}"


def audit_workspace(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    *,
    target_modules: list[str] | None = None,
    kernel_engine: str = "none",  # none | leanchecker | fast-lean-kernel
    log_fn: Callable[[str], None] | None = None,
) -> AuditReport:
    """Audit built modules using Lean `#print axioms` + optional independent kernel replay."""
    t0 = time.monotonic()
    emit = log_fn or (lambda _m: None)
    allowed = set(cfg.allowed_axioms)
    base_dirs = discover_base_olean_dirs(cfg.base_lean_dir, cfg.lean_bin)
    lean_path = os.pathsep.join([str(cfg.olean_dir.resolve()), *(str(d) for d in base_dirs)])

    audit_mods = graph.transitive_closure(target_modules) if target_modules else list(graph.topo_order)
    mod_results: dict[str, ModuleAuditResult] = {}

    for mod in audit_mods:
        sm = graph.modules[mod]
        rel = Path(*mod.split(".")).with_suffix(".olean")
        olean_path = cfg.olean_dir / rel
        if not olean_path.is_file():
            mod_results[mod] = ModuleAuditResult(
                module=mod,
                package=sm.package,
                status="UNBUILT",
                kernel_engine=kernel_engine,
                kernel_verdict="SKIPPED",
            )
            continue

        decls = _auditable_decls(sm.declarations)
        ok_run, found_map, raw_out = _run_print_axioms_for_module(cfg, mod, decls, lean_path)
        decl_res_list: list[DeclAuditResult] = []
        all_axioms: set[str] = set()
        all_forbidden: set[str] = set()
        proved_cnt = 0
        sorry_cnt = 0
        viol_cnt = 0

        for d in decls:
            if d.full_name not in found_map:
                # Try short fallback when declared inside section/open weirdness
                alt = next((k for k in found_map if k.endswith("." + d.short_name) or k == d.short_name), None)
                if alt is None:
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
                ax_set = found_map[alt]
            else:
                ax_set = found_map[d.full_name]

            all_axioms |= ax_set
            extra = sorted(ax_set - allowed)
            if "sorryAx" in ax_set:
                status = "SORRY"
                sorry_cnt += 1
                all_forbidden.add("sorryAx")
            elif extra:
                status = "FORBIDDEN_AXIOM"
                viol_cnt += 1
                all_forbidden |= set(extra)
            else:
                status = "PROVED"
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

        # Optional independent kernel replay
        k_verdict = "SKIPPED"
        k_wall = 0.0
        k_detail = ""
        if kernel_engine != "none":
            k_verdict, k_wall, k_detail = _run_independent_kernel(cfg, mod, kernel_engine, lean_path)
            emit(f"[KERNEL:{kernel_engine}] {mod} -> {k_verdict} ({k_wall:.2f}s)")

        if not ok_run and decls and not found_map:
            m_status = "AUDIT_ERROR"
        elif k_verdict == "REJECTED" or viol_cnt > 0:
            m_status = "AXIOM_VIOLATION"
        elif sorry_cnt > 0 or sm.has_sorry:
            # Distinguish direct sorry vs conditional dependency sorry
            if sm.has_sorry:
                m_status = "OPEN_SORRY"
            else:
                m_status = "CONDITIONAL"
        else:
            # Check if any workspace dependency is non-proved
            dep_statuses = [mod_results[d].status for d in graph.workspace_deps.get(mod, []) if d in mod_results]
            if any(st in ("AXIOM_VIOLATION", "AUDIT_ERROR") for st in dep_statuses):
                m_status = "AXIOM_VIOLATION"
            elif any(st in ("OPEN_SORRY", "CONDITIONAL") for st in dep_statuses):
                m_status = "CONDITIONAL"
            else:
                m_status = "PROVED"

        emit(
            f"[AUDIT] {mod}: {m_status} "
            f"(proved={proved_cnt}, sorry={sorry_cnt}, violations={viol_cnt})"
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
            kernel_detail=k_detail or ("" if ok_run else raw_out[-500:]),
            decl_results=decl_res_list,
        )

    counts = {
        "total_modules": len(mod_results),
        "proved": sum(1 for m in mod_results.values() if m.status == "PROVED"),
        "conditional": sum(1 for m in mod_results.values() if m.status == "CONDITIONAL"),
        "open_sorry": sum(1 for m in mod_results.values() if m.status == "OPEN_SORRY"),
        "axiom_violation": sum(1 for m in mod_results.values() if m.status == "AXIOM_VIOLATION"),
        "unbuilt": sum(1 for m in mod_results.values() if m.status == "UNBUILT"),
        "audit_error": sum(1 for m in mod_results.values() if m.status == "AUDIT_ERROR"),
    }
    all_clean = (
        counts["axiom_violation"] == 0
        and counts["audit_error"] == 0
        and counts["unbuilt"] == 0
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
    # Persist latest report snapshot for offline B-end review
    report_file = cfg.reports_dir / "latest_audit.json"
    report_file.write_text(json.dumps(report.to_dict(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return report


def build_self_contained_audit_slice(
    graph: WorkspaceGraph,
    target_module: str,
    target_decl: str | None = None,
) -> dict[str, Any]:
    """Deterministic non-Mathlib audit slice (0 AI): exposes every custom def/axiom/structure in transitive closure."""
    if target_module not in graph.modules:
        raise KeyError(f"Module {target_module!r} not found in workspace")
    closure = graph.transitive_closure([target_module])
    custom_defs: list[dict[str, Any]] = []
    custom_axioms: list[dict[str, Any]] = []
    target_decls: list[dict[str, Any]] = []
    static_flags: list[dict[str, Any]] = []

    for mod in closure:
        sm = graph.modules[mod]
        for f in sm.static_flags:
            static_flags.append({"module": mod, **f.to_dict()})
        for d in sm.declarations:
            if mod == target_module and (target_decl is None or d.full_name == target_decl or d.short_name == target_decl):
                target_decls.append(d.to_dict())
            if d.kind in ("def", "abbrev", "structure", "class", "inductive", "opaque"):
                custom_defs.append(d.to_dict())
            elif d.kind == "axiom":
                custom_axioms.append(d.to_dict())

    return {
        "module": target_module,
        "package": graph.modules[target_module].package,
        "transitive_workspace_modules": [
            {
                "module": m,
                "package": graph.modules[m].package,
                "sha256": graph.modules[m].source_sha256,
                "has_sorry": graph.modules[m].has_sorry,
            }
            for m in closure
        ],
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

    Strictly blind: passes ONLY the Lean declaration signature and expanded custom non-Mathlib
    definitions — NEVER any original paper text.
    """
    if not cfg.readback.enabled or not cfg.readback.endpoint or not cfg.readback.model:
        return {
            "ok": False,
            "error": (
                "Blind read-back is disabled by default (0-AI mode). "
                "Configure `.wb/workbench.json -> readback` with your own local Ollama or OpenAI-compatible endpoint to enable."
            ),
        }

    audit_slice = build_self_contained_audit_slice(graph, target_module, target_decl)
    if not audit_slice["target_declarations"]:
        return {"ok": False, "error": f"Declaration {target_decl!r} not found in {target_module!r}"}

    decl_obj = audit_slice["target_declarations"][0]
    defs_text = "\n".join(
        f"- [{d['module']}] `{d['signature']}`" for d in audit_slice["custom_non_mathlib_definitions"][:40]
    )
    prompt = (
        "You are a blind Lean 4 mathematical auditor. You have NO access to any original paper.\n"
        "Translate the Lean 4 declaration below literally into precise natural-language mathematics (Chinese + LaTeX),\n"
        "making ALL binders, implicit/explicit hypotheses, and non-Mathlib custom definitions explicit.\n"
        "Then list any potential vacuity, missing hypotheses, Nat truncated subtraction, or division-by-zero risks.\n\n"
        f"Target declaration ({decl_obj['full_name']} in {target_module}):\n```lean\n{decl_obj['signature']}\n```\n\n"
        f"Custom non-Mathlib definitions in transitive closure:\n{defs_text or '(none — pure Mathlib)'}\n"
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
