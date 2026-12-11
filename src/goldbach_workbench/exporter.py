"""Paper scaffolding and minimal transitive dependency closure exporter."""
from __future__ import annotations

import json
import os
import re
import shutil
import tarfile
import tempfile
import uuid
from pathlib import Path
from typing import Any

from .auditor import LEAN_ENV_AUDIT_SCRIPT
from .config import WorkbenchConfig, now_iso
from .merger import PKG_NAME_RE, WorkspaceGraph, import_package

MODULE_ROOT_RE = re.compile(r"^[A-Z][A-Za-z0-9_]*$")
IMPORT_MOD_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")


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
    if not PKG_NAME_RE.match(name):
        raise ValueError(f"Invalid paper name {name!r}; must match [A-Za-z][A-Za-z0-9_-]* (max 64 chars)")

    root_mod = module_root or _to_camel_root(name)
    if not MODULE_ROOT_RE.match(root_mod):
        raise ValueError(f"Invalid Lean module root {root_mod!r}; must match [A-Z][A-Za-z0-9_]*")

    dep_imports = list(dict.fromkeys(imp.strip() for imp in (imports or []) if imp.strip()))
    for imp in dep_imports:
        if not IMPORT_MOD_RE.match(imp):
            raise ValueError(f"Invalid Lean import module name {imp!r}")

    papers_root = cfg.papers_dir.resolve()
    paper_dir = (papers_root / name).resolve()
    if paper_dir.parent != papers_root:
        raise ValueError(f"Paper path escapes papers directory: {name!r}")
    if paper_dir.exists():
        raise FileExistsError(f"Paper directory already exists: {paper_dir}")

    lean_dir = paper_dir / "lean" / root_mod
    lean_dir.mkdir(parents=True, exist_ok=True)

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

    try:
        spec, graph = import_package(
            cfg,
            str(paper_dir),
            name=name,
            kind="paper",
            lean_root=paper_dir / "lean",
            only_roots=[root_mod],
            replace=False,
        )
    except Exception:
        shutil.rmtree(paper_dir, ignore_errors=True)
        raise
    return paper_dir, spec.name, graph


def _render_verify_bundle_script() -> str:
    env_script_literal = json.dumps(LEAN_ENV_AUDIT_SCRIPT)
    return f'''#!/usr/bin/env python3
"""Standalone zero-trust offline verifier for an exported Goldbach Workbench bundle (Python 3.10+ stdlib only).

Checks:
  1. Exact `lean-toolchain` and `lake-manifest.json` Mathlib revision alignment against `--base`.
  2. SHA-256 integrity of every `.lean` source file in `MANIFEST.json -> rests_on`.
  3. Clean compilation of every module in topological order from verified source.
  4. Authoritative Lean Environment full-constant axiom audit (`loadExts := false`) over ALL modules
     in the closure (covering public, private, indented, Unicode, and macro-generated constants).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import secrets
import subprocess
import sys
import tempfile
from pathlib import Path

LEAN_ENV_AUDIT_SCRIPT = {env_script_literal}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_mathlib_rev(manifest_path: Path) -> str:
    if not manifest_path.is_file():
        return ""
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return ""
    for entry in data.get("packages", []):
        if isinstance(entry, dict) and str(entry.get("name", "")).strip().lower() == "mathlib":
            return str(entry.get("rev", "")).strip()
    return ""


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


def resolve_sysroot(lean_bin: str) -> str:
    p = Path(lean_bin).resolve()
    cand = p.parent.parent
    if (cand / "lib" / "lean").is_dir():
        return str(cand)
    out = subprocess.check_output([lean_bin, "--print-prefix"], text=True).strip()
    return str(Path(out).resolve())


def main() -> int:
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "MANIFEST.json").read_text(encoding="utf-8"))
    ap = argparse.ArgumentParser(description="Verify exported Lean 4 bundle against a CI-aligned base")
    ap.add_argument("--base", type=Path, required=True, help="CI-aligned lean/ directory (containing lean-toolchain & .lake)")
    ap.add_argument("--lean", type=str, default="lean", help="Path to lean binary")
    ap.add_argument("--strict-options", action="store_true", help="Enable -DautoImplicit=false -DrelaxedAutoImplicit=false")
    args = ap.parse_args()

    base_lean = args.base.resolve()
    if (base_lean / "lean" / "lean-toolchain").is_file():
        base_lean = base_lean / "lean"

    # 1. Verify toolchain & Mathlib commit alignment
    tc = (base_lean / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != manifest["toolchain"]:
        print(f"ERROR: toolchain mismatch: base={{tc}} vs bundle={{manifest['toolchain']}}", file=sys.stderr)
        return 2
    expected_mathlib = str(manifest.get("mathlib_rev") or "").strip()
    base_mathlib = parse_mathlib_rev(base_lean / "lake-manifest.json")
    if expected_mathlib and base_mathlib and base_mathlib != expected_mathlib:
        print(f"ERROR: Mathlib rev mismatch: base={{base_mathlib}} vs bundle={{expected_mathlib}}", file=sys.stderr)
        return 2

    # 2. Verify SHA-256 integrity of every bundled source file
    lean_root = here / "lean"
    rests_on = manifest.get("rests_on", [])
    if not rests_on:
        print("ERROR: MANIFEST.json has empty rests_on list", file=sys.stderr)
        return 2
    for entry in rests_on:
        mod = entry["module"]
        expected_sha = str(entry.get("sha256") or "").strip()
        src = lean_root / Path(*mod.split(".")).with_suffix(".lean")
        if not src.is_file():
            print(f"ERROR: missing bundled source file {{src}}", file=sys.stderr)
            return 2
        actual_sha = sha256_file(src)
        if not expected_sha or actual_sha != expected_sha:
            print(
                f"ERROR: SHA-256 integrity mismatch for {{mod}}: expected={{expected_sha}} actual={{actual_sha}}",
                file=sys.stderr,
            )
            return 2
    print(f"[integrity] OK — verified SHA-256 of {{len(rests_on)}} source module(s)")

    # 3. Clean compile all modules from verified source
    base_dirs = discover_base_olean_dirs(base_lean, args.lean)
    allowed = set(manifest.get("allowed_axioms", ["propext", "Classical.choice", "Quot.sound"]))
    sysroot = resolve_sysroot(args.lean)

    with tempfile.TemporaryDirectory(prefix="gb-bundle-verify-") as td:
        out_dir = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(out_dir), *(str(d) for d in base_dirs)])
        lean_bin_dir = str(Path(args.lean).resolve().parent)
        env["PATH"] = lean_bin_dir + os.pathsep + env.get("PATH", "")

        all_mods: list[str] = []
        for entry in rests_on:
            mod = entry["module"]
            all_mods.append(mod)
            src = lean_root / Path(*mod.split(".")).with_suffix(".lean")
            out_olean = out_dir / Path(*mod.split(".")).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            print(f"[build] {{mod}} ...")
            cmd = [args.lean, "--tstack=400000", "-R", str(lean_root)]
            if args.strict_options:
                cmd.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
            cmd.extend(["-o", str(out_olean), str(src)])
            res = subprocess.run(cmd, env=env)
            if res.returncode != 0:
                return res.returncode

        # 4. Authoritative Lean Environment full-constant axiom audit over ALL bundled modules
        nonce = secrets.token_hex(12)
        sentinel = f"__GB_BUNDLE_AUDIT_{{nonce}}__:"
        runner = out_dir / "_VerifyAuditEnv.lean"
        runner.write_text(LEAN_ENV_AUDIT_SCRIPT, encoding="utf-8", newline="\\n")
        res = subprocess.run(
            [args.lean, "--run", str(runner), sysroot, sentinel, *all_mods],
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print(f"ERROR: Lean env audit failed:\\n{{res.stdout}}\\n{{res.stderr}}", file=sys.stderr)
            return 3

        payload = None
        for line in reversed((res.stdout or "").splitlines()):
            if line.startswith(sentinel):
                payload = json.loads(line[len(sentinel):])
                break
        if not isinstance(payload, dict):
            print("ERROR: missing structured audit output from Lean env auditor", file=sys.stderr)
            return 3

        total_consts = 0
        for mod in all_mods:
            entries = payload.get(mod)
            if not isinstance(entries, list):
                print(f"ERROR: missing audit report for module {{mod}}", file=sys.stderr)
                return 3
            for item in entries:
                total_consts += 1
                cname = str(item.get("name", ""))
                kind = str(item.get("kind", ""))
                axs = {{str(a) for a in (item.get("axioms") or []) if str(a)}}
                extra = sorted(axs - allowed)
                if kind == "axiom" and cname not in allowed and cname not in extra:
                    extra = sorted(set(extra) | {{cname}})
                if extra:
                    print(f"ERROR: disallowed axioms in {{mod}} :: {{cname}} ({{kind}}): {{extra}}", file=sys.stderr)
                    return 4

        print(
            f"[audit] OK — verified {{total_consts}} constant(s) across {{len(all_mods)}} module(s) "
            f"strictly within {{sorted(allowed)}}"
        )

    print("BUNDLE VERIFIED SUCCESSFULLY")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
'''


def _assert_safe_overwrite_target(cfg: WorkbenchConfig, target: Path) -> None:
    resolved = target.resolve()
    home = Path.home().resolve()
    wb = cfg.workbench_root.resolve()
    forbidden = {Path("/"), home, wb}
    if resolved in forbidden or resolved in wb.parents or resolved in home.parents:
        raise ValueError(f"Refusing to overwrite protected directory: {resolved}")


def export_minimal_bundle(
    cfg: WorkbenchConfig,
    graph: WorkspaceGraph,
    target_modules: list[str],
    output_path: Path,
    *,
    include_oleans: bool = False,
    allow_sorry: bool = False,
    overwrite: bool = False,
) -> dict[str, Any]:
    """Export only the minimal transitive dependency closure of `target_modules` as a directory or .tar.gz."""
    unknown = [m for m in target_modules if m not in graph.modules]
    if unknown:
        raise KeyError(f"Unknown module(s): {', '.join(unknown)}")

    closure = graph.transitive_closure(target_modules)
    if not allow_sorry:
        dirty: list[str] = []
        for mod in closure:
            sm = graph.modules[mod]
            if sm.has_sorry:
                dirty.append(f"{mod} (contains sorry/admit)")
            for fl in sm.static_flags:
                if fl.severity == "error":
                    dirty.append(f"{mod} ({fl.code})")
        if dirty:
            raise ValueError(
                "Refusing to export bundle with unresolved sorry or error-level flags in closure: "
                + ", ".join(dirty[:8])
                + ". Fix them or pass --allow-sorry to export a draft bundle."
            )

    cfg.ensure_dirs()
    out_resolved = output_path.expanduser().resolve()
    as_tar = out_resolved.name.endswith(".tar.gz") or out_resolved.name.endswith(".tgz")

    if not as_tar and out_resolved.exists():
        if not overwrite:
            raise FileExistsError(
                f"Export target directory already exists: {out_resolved}. "
                "Choose a new path or pass --overwrite explicitly."
            )
        _assert_safe_overwrite_target(cfg, out_resolved)

    staging = (
        cfg.tmp_dir / f"export-{os.getpid()}-{uuid.uuid4().hex[:8]}"
        if as_tar
        else out_resolved
    )
    if staging.exists():
        shutil.rmtree(staging)
    (staging / "lean").mkdir(parents=True, exist_ok=True)

    roots: set[str] = set()
    rests_on: list[dict[str, Any]] = []
    target_public_decls: list[str] = []

    try:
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
                    if d.visibility != "private" and d.kind in ("theorem", "lemma", "def", "abbrev", "axiom", "opaque"):
                        target_public_decls.append(d.full_name)
            if include_oleans:
                olean_src = cfg.olean_dir / Path(*mod.split(".")).with_suffix(".olean")
                if olean_src.is_file():
                    olean_dst = staging / "olean" / Path(*mod.split(".")).with_suffix(".olean")
                    olean_dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(olean_src, olean_dst)
                    for ext in ("server", "private"):
                        part = Path(str(olean_src) + f".{ext}")
                        if part.is_file():
                            shutil.copy2(part, Path(str(olean_dst) + f".{ext}"))

        # Copy pinned toolchain + manifest
        for fname in ("lean-toolchain", "lake-manifest.json"):
            src = cfg.base_lean_dir / fname
            if src.is_file():
                shutil.copy2(src, staging / fname)

        # Minimal standalone lakefile.toml with valid top-level [leanOptions]
        lake_lines = [
            'name = "exported_bundle"',
            'srcDir = "lean"',
            "",
            "[leanOptions]",
            "autoImplicit = false",
            "relaxedAutoImplicit = false",
            "pp.unicode.fun = true",
            "maxHeartbeats = 4000000",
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
            "schema_version": 2,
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
        verify_script.write_text(_render_verify_bundle_script(), encoding="utf-8", newline="\n")
        try:
            verify_script.chmod(0o755)
        except OSError:
            pass

        if as_tar:
            out_resolved.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_tar = tempfile.mkstemp(dir=out_resolved.parent, prefix=".bundle-", suffix=".tmp")
            os.close(fd)
            tmp_tar_path = Path(tmp_tar)
            try:
                arc_root = out_resolved.name.removesuffix(".tar.gz").removesuffix(".tgz")
                with tarfile.open(tmp_tar_path, mode="w:gz") as tf:
                    tf.add(staging, arcname=arc_root)
                os.replace(tmp_tar_path, out_resolved)
            finally:
                tmp_tar_path.unlink(missing_ok=True)
    finally:
        if as_tar:
            shutil.rmtree(staging, ignore_errors=True)

    return {
        "ok": True,
        "output": str(out_resolved),
        "format": "tar.gz" if as_tar else "directory",
        "module_count": len(closure),
        "roots": sorted(roots),
        "target_modules": list(target_modules),
        "include_oleans": include_oleans,
        "allow_sorry": allow_sorry,
    }
