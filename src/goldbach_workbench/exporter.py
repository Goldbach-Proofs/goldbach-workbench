"""Paper scaffolding and minimal transitive dependency closure exporter."""
from __future__ import annotations

import json
import os
import re
import shutil
import tarfile
from pathlib import Path
from typing import Any

from .config import WorkbenchConfig, now_iso
from .merger import WorkspaceGraph, import_package

MODULE_ROOT_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*$")


def _to_camel_root(name: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", name) if p]
    camel = "".join(p[0].upper() + p[1:] for p in parts)
    if not camel or not camel[0].isalpha():
        camel = "Paper" + camel
    return camel


def create_paper_project(
    cfg: WorkbenchConfig,
    name: str,
    *,
    module_root: str | None = None,
    imports: list[str] | None = None,
    description: str = "",
) -> tuple[Path, str, WorkspaceGraph]:
    """Scaffold a new formalization paper pre-wired to the workbench's merged libraries (0 AI)."""
    root_mod = module_root or _to_camel_root(name)
    if not MODULE_ROOT_RE.match(root_mod):
        raise ValueError(f"Invalid Lean module root {root_mod!r}; must match [A-Z][A-Za-z0-9_]*")

    paper_dir = (cfg.papers_dir / name).resolve()
    if paper_dir.exists():
        raise FileExistsError(f"Paper directory already exists: {paper_dir}")

    lean_dir = paper_dir / "lean" / root_mod
    lean_dir.mkdir(parents=True, exist_ok=True)

    dep_imports = list(dict.fromkeys(imp.strip() for imp in (imports or []) if imp.strip()))

    defs_src = (
        f"import Mathlib\n\n"
        f"/-!\n"
        f"# {name} — Core Definitions\n\n"
        f"{description or 'Custom mathematical definitions for this paper (separated from proofs for easy auditing).'}\n"
        f"-/\n\n"
        f"namespace {root_mod}\n\n"
        f"/-- Placeholder domain definition; replace with your paper's core object. -/\n"
        f"def PaperSampleBound (n : ℕ) : Prop :=\n"
        f"  0 ≤ n\n\n"
        f"end {root_mod}\n"
    )
    (lean_dir / "Defs.lean").write_text(defs_src, encoding="utf-8", newline="\n")

    import_lines = ["import Mathlib", f"import {root_mod}.Defs"]
    for imp in dep_imports:
        if imp not in ("Mathlib", f"{root_mod}.Defs"):
            import_lines.append(f"import {imp}")

    main_src = (
        "\n".join(import_lines)
        + "\n\n"
        f"/-!\n"
        f"# {name} — Main Theorems\n\n"
        f"Created by Goldbach Formalization Workbench ({cfg.toolchain}).\n"
        f"-/\n\n"
        f"namespace {root_mod}\n\n"
        f"/-- Main theorem template; replace with your formal statement and proof. -/\n"
        f"theorem main_result (n : ℕ) : PaperSampleBound n := by\n"
        f"  exact Nat.zero_le n\n\n"
        f"end {root_mod}\n"
    )
    (lean_dir / "Main.lean").write_text(main_src, encoding="utf-8", newline="\n")

    meta = {
        "name": name,
        "module_root": root_mod,
        "description": description,
        "imports": dep_imports,
        "toolchain": cfg.toolchain,
        "mathlib_rev": cfg.mathlib_rev,
        "created_at": now_iso(),
    }
    (paper_dir / "paper.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    spec, graph = import_package(
        cfg,
        str(paper_dir),
        name=name,
        kind="paper",
        lean_root=paper_dir / "lean",
        only_roots=[root_mod],
        replace=False,
    )
    return paper_dir, spec.name, graph


VERIFY_BUNDLE_SCRIPT = '''#!/usr/bin/env python3
"""Standalone offline verifier for an exported Goldbach Workbench bundle (Python 3.10+ stdlib only)."""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

AXIOMS_LIST_RE = re.compile(r"'([^']+)'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]", re.S)
AXIOMS_NONE_RE = re.compile(r"'([^']+)'\\s+does not depend on any axioms")


def discover_base_olean_dirs(base_lean: Path, lean_bin: str) -> list[Path]:
    dirs: list[Path] = []
    root_lib = base_lean / ".lake" / "build" / "lib" / "lean"
    if root_lib.is_dir():
        dirs.append(root_lib.resolve())
    pkgs = base_lean / ".lake" / "packages"
    if pkgs.is_dir():
        for p in sorted(pkgs.glob("*/.lake/build/lib/lean")):
            if p.is_dir():
                dirs.append(p.resolve())
    sysroot = subprocess.check_output([lean_bin, "--print-libdir"], text=True).strip()
    if Path(sysroot).is_dir():
        dirs.append(Path(sysroot).resolve())
    return dirs


def main() -> int:
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "MANIFEST.json").read_text(encoding="utf-8"))
    ap = argparse.ArgumentParser(description="Verify exported Lean 4 bundle against a CI-aligned base")
    ap.add_argument("--base", type=Path, required=True, help="CI-aligned lean/ directory (containing lean-toolchain & .lake)")
    ap.add_argument("--lean", type=str, default="lean", help="Path to lean binary")
    args = ap.parse_args()

    base_lean = args.base.resolve()
    if (base_lean / "lean" / "lean-toolchain").is_file():
        base_lean = base_lean / "lean"
    tc = (base_lean / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != manifest["toolchain"]:
        print(f"ERROR: toolchain mismatch: base={tc} vs bundle={manifest['toolchain']}", file=sys.stderr)
        return 2

    base_dirs = discover_base_olean_dirs(base_lean, args.lean)
    lean_root = here / "lean"
    allowed = set(manifest.get("allowed_axioms", ["propext", "Classical.choice", "Quot.sound"]))

    with tempfile.TemporaryDirectory(prefix="gb-bundle-verify-") as td:
        out_dir = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(out_dir), *(str(d) for d in base_dirs)])
        for entry in manifest["rests_on"]:
            mod = entry["module"]
            src = lean_root / Path(*mod.split(".")).with_suffix(".lean")
            out_olean = out_dir / Path(*mod.split(".")).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            print(f"[build] {mod} ...")
            res = subprocess.run([args.lean, "--tstack=400000", "-R", str(lean_root), "-o", str(out_olean), str(src)], env=env)
            if res.returncode != 0:
                return res.returncode

        target_decls = manifest.get("target_public_declarations", [])
        if target_decls:
            audit_src = out_dir / "_VerifyAudit.lean"
            lines = [f"import {m}" for m in manifest["target_modules"]] + [""] + [f"#print axioms {d}" for d in target_decls]
            audit_src.write_text("\\n".join(lines) + "\\n", encoding="utf-8")
            res = subprocess.run([args.lean, "-R", str(out_dir), str(audit_src)], env=env, capture_output=True, text=True)
            out = (res.stdout or "") + "\\n" + (res.stderr or "")
            found: dict[str, set[str]] = {}
            for m in AXIOMS_LIST_RE.finditer(out):
                found[m.group(1).strip()] = {a.strip() for a in m.group(2).split(",") if a.strip()}
            for m0 in AXIOMS_NONE_RE.finditer(out):
                found[m0.group(1).strip()] = set()
            for decl in target_decls:
                if decl not in found:
                    print(f"ERROR: missing axiom report for {decl}", file=sys.stderr)
                    return 3
                extra = sorted(found[decl] - allowed)
                if extra:
                    print(f"ERROR: disallowed axioms in {decl}: {extra}", file=sys.stderr)
                    return 4
            print(f"[audit] OK — {len(target_decls)} target declarations strictly within {sorted(allowed)}")

    print("BUNDLE VERIFIED SUCCESSFULLY")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
'''


def export_minimal_bundle(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    target_modules: list[str],
    output_path: Path,
    *,
    include_oleans: bool = False,
) -> dict[str, Any]:
    """Export only the minimal transitive dependency closure of `target_modules` as a directory or .tar.gz."""
    unknown = [m for m in target_modules if m not in graph.modules]
    if unknown:
        raise KeyError(f"Unknown module(s): {', '.join(unknown)}")

    closure = graph.transitive_closure(target_modules)
    out_resolved = output_path.expanduser().resolve()
    as_tar = out_resolved.name.endswith(".tar.gz") or out_resolved.name.endswith(".tgz")

    staging = (
        cfg.tmp_dir / f"export-{os.getpid()}"
        if as_tar
        else out_resolved
    )
    if staging.exists():
        shutil.rmtree(staging)
    (staging / "lean").mkdir(parents=True, exist_ok=True)

    roots: set[str] = set()
    rests_on: list[dict[str, Any]] = []
    target_public_decls: list[str] = []

    for mod in closure:
        sm = graph.modules[mod]
        rel = Path(*mod.split(".")).with_suffix(".lean")
        dst = staging / "lean" / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(sm.abs_path, dst)
        roots.add(mod.split(".", 1)[0])
        rests_on.append(
            {
                "module": mod,
                "package": sm.package,
                "sha256": sm.source_sha256,
                "cache_key": graph.cache_keys.get(mod, ""),
                "has_sorry": sm.has_sorry,
            }
        )
        if mod in target_modules:
            for d in sm.declarations:
                if d.visibility != "private" and d.kind in ("theorem", "lemma", "def", "abbrev"):
                    target_public_decls.append(d.full_name)
        if include_oleans:
            olean_src = cfg.olean_dir / Path(*mod.split(".")).with_suffix(".olean")
            if olean_src.is_file():
                olean_dst = staging / "olean" / Path(*mod.split(".")).with_suffix(".olean")
                olean_dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(olean_src, olean_dst)

    # Copy pinned toolchain + manifest
    for fname in ("lean-toolchain", "lake-manifest.json"):
        src = cfg.base_lean_dir / fname
        if src.is_file():
            shutil.copy2(src, staging / fname)

    # Minimal standalone lakefile.toml
    lake_lines = [
        'name = "exported_bundle"',
        'srcDir = "lean"',
        "",
        "[[require]]",
        'name = "mathlib"',
        'git = "https://github.com/leanprover-community/mathlib4"',
        f'rev = "{cfg.mathlib_rev or "main"}"',
        "",
    ]
    for r in sorted(roots):
        lake_lines.extend(["[[lean_lib]]", f'name = "{r}"', ""])
    (staging / "lakefile.toml").write_text("\n".join(lake_lines), encoding="utf-8")

    manifest = {
        "schema_version": 1,
        "exported_at": now_iso(),
        "toolchain": cfg.toolchain,
        "mathlib_rev": cfg.mathlib_rev,
        "base_snapshot_id": cfg.base_snapshot_id,
        "allowed_axioms": cfg.allowed_axioms,
        "target_modules": list(target_modules),
        "target_public_declarations": target_public_decls,
        "roots": sorted(roots),
        "rests_on": rests_on,
        "edges": [
            {"from": m, "to": d}
            for m in closure
            for d in graph.workspace_deps.get(m, [])
            if d in closure
        ],
    }
    (staging / "MANIFEST.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    verify_script = staging / "verify_bundle.py"
    verify_script.write_text(VERIFY_BUNDLE_SCRIPT, encoding="utf-8", newline="\n")
    try:
        verify_script.chmod(0o755)
    except OSError:
        pass

    if as_tar:
        out_resolved.parent.mkdir(parents=True, exist_ok=True)
        with tarfile.open(out_resolved, mode="w:gz") as tf:
            tf.add(staging, arcname=out_resolved.name.removesuffix(".tar.gz").removesuffix(".tgz"))
        shutil.rmtree(staging, ignore_errors=True)

    return {
        "ok": True,
        "output": str(out_resolved),
        "format": "tar.gz" if as_tar else "directory",
        "module_count": len(closure),
        "roots": sorted(roots),
        "target_modules": list(target_modules),
        "include_oleans": include_oleans,
    }
