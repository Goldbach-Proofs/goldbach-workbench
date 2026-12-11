"""Multi-library importer, CI alignment checker, cross-package DAG builder, and VS Code/Lake sync."""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .config import (
    BASE_IMPORT_PREFIXES,
    PackageSpec,
    WorkbenchConfig,
    discover_base_olean_dirs,
    now_iso,
)
from .scanner import ScannedModule, discover_package_layout, scan_lean_module

CACHE_KEY_VERSION = "gb-workbench-v2"
PKG_NAME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_-]{0,63}$")


@dataclass
class WorkspaceGraph:
    modules: dict[str, ScannedModule]
    package_modules: dict[str, list[str]]
    # module -> direct workspace module dependencies (intra- and cross-package)
    workspace_deps: dict[str, list[str]]
    # module -> direct base foundation imports (Mathlib, Init, ResearchSupport, ...)
    base_deps: dict[str, list[str]]
    # module -> unresolved imports
    missing_deps: dict[str, list[str]]
    # module -> reverse dependents inside workspace
    dependents: dict[str, list[str]]
    # cross-package edges: (from_pkg, from_mod, to_pkg, to_mod)
    cross_package_edges: list[tuple[str, str, str, str]]
    topo_order: list[str]
    cycle: list[str] = field(default_factory=list)
    cache_keys: dict[str, str] = field(default_factory=dict)
    source_fingerprints: dict[str, str] = field(default_factory=dict)
    collisions: list[str] = field(default_factory=list)

    def compute_cache_keys(
        self,
        base_snapshot_id: str,
        toolchain: str,
        *,
        strict_options: bool = False,
    ) -> dict[str, str]:
        """Compute transitive cache keys parameterized by compiler options."""
        out: dict[str, str] = {}
        for mod in self.topo_order:
            sm = self.modules[mod]
            dep_keys = [out[d] for d in self.workspace_deps.get(mod, []) if d in out]
            out[mod] = compute_module_cache_key(
                base_snapshot_id=base_snapshot_id,
                toolchain=toolchain,
                module=mod,
                source_sha256=sm.source_sha256,
                direct_dep_keys=dep_keys,
                strict_options=strict_options,
            )
        return out

    def transitive_closure(self, targets: list[str]) -> list[str]:
        """Return target modules + all transitive workspace dependencies in topological order."""
        seen: set[str] = set()
        stack = [t for t in targets if t in self.modules]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            for dep in self.workspace_deps.get(cur, []):
                if dep not in seen:
                    stack.append(dep)
        return [m for m in self.topo_order if m in seen]

    def transitive_dependents(self, targets: list[str]) -> list[str]:
        seen: set[str] = set()
        stack = [t for t in targets if t in self.modules]
        while stack:
            cur = stack.pop()
            for nxt in self.dependents.get(cur, []):
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return [m for m in self.topo_order if m in seen]


def _is_git_url(source: str) -> bool:
    return source.startswith(("https://", "http://", "git@", "ssh://"))


def _sanitize_pkg_name(raw: str) -> str:
    stem = raw.rstrip("/").rsplit("/", 1)[-1]
    if stem.endswith(".git"):
        stem = stem[:-4]
    cleaned = re.sub(r"[^A-Za-z0-9_-]+", "-", stem).strip("-")
    if not cleaned or not cleaned[0].isalpha():
        cleaned = "lib-" + (cleaned or "pkg")
    return cleaned[:64]


def _get_git_rev(path: Path) -> str:
    if not (path / ".git").exists():
        return ""
    try:
        return subprocess.check_output(
            ["git", "-C", str(path), "rev-parse", "--short=12", "HEAD"],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=10,
        ).strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def _base_module_exists(base_olean_dirs: list[Path], mod: str) -> bool:
    rel = Path(*mod.split(".")).with_suffix(".olean")
    return any((d / rel).is_file() for d in base_olean_dirs)


def _is_base_import(mod: str, base_olean_dirs: list[Path]) -> bool:
    root = mod.split(".", 1)[0]
    if root in BASE_IMPORT_PREFIXES:
        return True
    return _base_module_exists(base_olean_dirs, mod)


def compute_module_cache_key(
    *,
    base_snapshot_id: str,
    toolchain: str,
    module: str,
    source_sha256: str,
    direct_dep_keys: list[str],
    strict_options: bool = False,
) -> str:
    """Content-addressed cache key covering base snapshot, toolchain, compile mode, source, and direct deps."""
    h = hashlib.sha256()
    h.update(CACHE_KEY_VERSION.encode("ascii") + b"\0")
    h.update(base_snapshot_id.encode("ascii") + b"\0")
    h.update(toolchain.encode("utf-8") + b"\0")
    h.update((b"strict=1" if strict_options else b"strict=0") + b"\0")
    h.update(module.encode("utf-8") + b"\0")
    h.update(source_sha256.encode("ascii") + b"\0")
    for dk in sorted(direct_dep_keys):
        h.update(dk.encode("ascii") + b"\0")
    return h.hexdigest()


def compute_source_fingerprint(
    *,
    base_snapshot_id: str,
    toolchain: str,
    module: str,
    source_sha256: str,
    direct_dep_fingerprints: list[str],
) -> str:
    """Mode-independent transitive source fingerprint used to detect stale .olean files during audit."""
    h = hashlib.sha256()
    h.update(b"gb-src-fp-v1\0")
    h.update(base_snapshot_id.encode("ascii") + b"\0")
    h.update(toolchain.encode("utf-8") + b"\0")
    h.update(module.encode("utf-8") + b"\0")
    h.update(source_sha256.encode("ascii") + b"\0")
    for fp in sorted(direct_dep_fingerprints):
        h.update(fp.encode("ascii") + b"\0")
    return h.hexdigest()


def check_alignment(
    cfg: WorkbenchConfig,
    pkg_toolchain: str,
    pkg_mathlib_rev: str,
) -> tuple[str, str]:
    """Compare imported package toolchain & Mathlib revision against workbench CI baseline."""
    notes: list[str] = []
    mismatch = False
    inherited = False

    if not pkg_toolchain:
        inherited = True
        notes.append(f"No lean-toolchain in package; inheriting CI baseline ({cfg.toolchain})")
    elif pkg_toolchain != cfg.toolchain:
        mismatch = True
        notes.append(f"Toolchain mismatch: package={pkg_toolchain} vs workbench={cfg.toolchain}")

    if not pkg_mathlib_rev:
        inherited = True
        notes.append(f"No lake-manifest.json mathlib pin; inheriting CI Mathlib ({cfg.mathlib_rev[:12]})")
    elif cfg.mathlib_rev and pkg_mathlib_rev != cfg.mathlib_rev:
        mismatch = True
        notes.append(f"Mathlib rev mismatch: package={pkg_mathlib_rev[:12]} vs workbench={cfg.mathlib_rev[:12]}")

    if mismatch:
        return "mismatch", "; ".join(notes)
    if inherited:
        return "inherited", "; ".join(notes)
    return "aligned", f"Exact match with CI baseline ({cfg.toolchain}, mathlib@{cfg.mathlib_rev[:12]})"


def scan_workspace(cfg: WorkbenchConfig) -> WorkspaceGraph:
    """Scan all enabled packages in the workbench and assemble the full cross-package DAG."""
    base_dirs = discover_base_olean_dirs(cfg.base_lean_dir, cfg.lean_bin)
    modules: dict[str, ScannedModule] = {}
    package_modules: dict[str, list[str]] = {}
    collisions: list[str] = []

    for pkg in cfg.packages:
        if not pkg.enabled:
            continue
        lean_root = Path(pkg.lean_root)
        if not lean_root.is_dir():
            package_modules[pkg.name] = []
            continue
        layout = discover_package_layout(
            Path(pkg.local_path),
            explicit_lean_root=lean_root,
            only_roots=pkg.roots or None,
            exclude_modules=pkg.exclude_modules or None,
        )
        mod_names: list[str] = []
        for mod_name, abs_path in layout.modules.items():
            if mod_name in modules:
                owner = modules[mod_name].package
                collisions.append(f"{mod_name} (owned by {owner!r}, duplicated in {pkg.name!r})")
                continue
            sm = scan_lean_module(mod_name, pkg.name, abs_path, layout.lean_root)
            modules[mod_name] = sm
            mod_names.append(mod_name)
        package_modules[pkg.name] = sorted(mod_names)

    workspace_deps: dict[str, list[str]] = {}
    base_deps: dict[str, list[str]] = {}
    missing_deps: dict[str, list[str]] = {}
    dependents: dict[str, list[str]] = {m: [] for m in modules}
    cross_edges: list[tuple[str, str, str, str]] = []

    for mod_name, sm in sorted(modules.items()):
        w_deps: list[str] = []
        b_deps: list[str] = []
        m_deps: list[str] = []
        for imp in sm.imports:
            if imp in modules:
                w_deps.append(imp)
                dependents[imp].append(mod_name)
                dep_pkg = modules[imp].package
                if dep_pkg != sm.package:
                    cross_edges.append((sm.package, mod_name, dep_pkg, imp))
            elif _is_base_import(imp, base_dirs):
                b_deps.append(imp)
            else:
                m_deps.append(imp)
        workspace_deps[mod_name] = w_deps
        base_deps[mod_name] = b_deps
        missing_deps[mod_name] = m_deps

    # Cycle detection (DFS) + deterministic Kahn topological sort
    state: dict[str, int] = {}
    cycle: list[str] = []

    def dfs(u: str, stack: list[str]) -> bool:
        state[u] = 1
        stack.append(u)
        for v in workspace_deps.get(u, []):
            st = state.get(v, 0)
            if st == 1:
                idx = stack.index(v)
                cycle.extend(stack[idx:] + [v])
                return True
            if st == 0 and dfs(v, stack):
                return True
        stack.pop()
        state[u] = 2
        return False

    for m in sorted(modules):
        if state.get(m, 0) == 0:
            if dfs(m, []):
                break

    topo_order: list[str] = []
    if not cycle:
        in_deg = {m: len(workspace_deps[m]) for m in modules}
        ready = sorted(m for m, d in in_deg.items() if d == 0)
        while ready:
            cur = ready.pop(0)
            topo_order.append(cur)
            for nxt in sorted(dependents.get(cur, [])):
                in_deg[nxt] -= 1
                if in_deg[nxt] == 0:
                    ready.append(nxt)
                    ready.sort()

    # Compute transitive content-addressed cache keys and source fingerprints in topological order
    cache_keys: dict[str, str] = {}
    source_fingerprints: dict[str, str] = {}
    for mod in topo_order:
        sm = modules[mod]
        dep_keys = [cache_keys[d] for d in workspace_deps[mod] if d in cache_keys]
        dep_fps = [source_fingerprints[d] for d in workspace_deps[mod] if d in source_fingerprints]
        cache_keys[mod] = compute_module_cache_key(
            base_snapshot_id=cfg.base_snapshot_id,
            toolchain=cfg.toolchain,
            module=mod,
            source_sha256=sm.source_sha256,
            direct_dep_keys=dep_keys,
            strict_options=False,
        )
        source_fingerprints[mod] = compute_source_fingerprint(
            base_snapshot_id=cfg.base_snapshot_id,
            toolchain=cfg.toolchain,
            module=mod,
            source_sha256=sm.source_sha256,
            direct_dep_fingerprints=dep_fps,
        )

    return WorkspaceGraph(
        modules=modules,
        package_modules=package_modules,
        workspace_deps=workspace_deps,
        base_deps=base_deps,
        missing_deps=missing_deps,
        dependents=dependents,
        cross_package_edges=cross_edges,
        topo_order=topo_order,
        cycle=cycle,
        cache_keys=cache_keys,
        source_fingerprints=source_fingerprints,
        collisions=collisions,
    )


def import_package(
    cfg: WorkbenchConfig,
    source: str,
    *,
    name: str | None = None,
    kind: str = "library",
    lean_root: Path | None = None,
    only_roots: list[str] | None = None,
    exclude_modules: list[str] | None = None,
    git_ref: str | None = None,
    allow_mismatch: bool = False,
    replace: bool = False,
) -> tuple[PackageSpec, WorkspaceGraph]:
    """Import a local Lean project or Git repository into the workbench with alignment & collision checks."""
    pkg_name = name or _sanitize_pkg_name(source)
    if not PKG_NAME_RE.match(pkg_name):
        raise ValueError(f"Invalid package name {pkg_name!r}; must match [A-Za-z][A-Za-z0-9_-]*")

    existing = cfg.get_package(pkg_name)
    if existing is not None and not replace:
        raise ValueError(f"Package {pkg_name!r} already exists in workbench. Pass --replace to overwrite.")

    cfg.ensure_dirs()
    staged_clone_dir: Path | None = None
    final_clone_dir: Path | None = None

    if _is_git_url(source):
        if git_ref and git_ref.startswith("-"):
            raise ValueError(f"Invalid git_ref {git_ref!r}: must not start with '-'")
        final_clone_dir = (cfg.repos_dir / pkg_name).resolve()
        staged_clone_dir = (cfg.tmp_dir / f"clone-{pkg_name}-{uuid.uuid4().hex[:8]}").resolve()
        cmd = [
            "git",
            "clone",
            "--depth",
            "1",
            "-c",
            "core.hooksPath=/dev/null",
            "--no-recurse-submodules",
        ]
        if git_ref:
            cmd.extend(["--branch", git_ref])
        cmd.extend(["--", source, str(staged_clone_dir)])
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
        if res.returncode != 0:
            shutil.rmtree(staged_clone_dir, ignore_errors=True)
            raise RuntimeError(f"git clone failed ({res.returncode}): {res.stderr.strip()}")
        local_path = staged_clone_dir
    else:
        local_path = Path(source).expanduser().resolve()
        if not local_path.is_dir():
            raise FileNotFoundError(f"Source directory not found: {local_path}")

    try:
        layout = discover_package_layout(
            local_path,
            explicit_lean_root=lean_root,
            only_roots=only_roots,
            exclude_modules=exclude_modules,
        )
        if not layout.modules:
            raise ValueError(
                f"No valid Lean modules discovered under {layout.lean_root}. "
                "Check --lean-root or --only-roots filters."
            )

        alignment_status, alignment_notes = check_alignment(cfg, layout.toolchain, layout.mathlib_rev)
        if alignment_status == "mismatch" and not allow_mismatch:
            raise ValueError(
                f"CI alignment check failed for {pkg_name!r}: {alignment_notes}. "
                "Align lean-toolchain / lake-manifest.json or pass --allow-mismatch to import anyway."
            )

        # Check module name collisions against other registered packages
        existing_graph = scan_workspace(cfg)
        collisions: list[str] = []
        for mod_name in sorted(layout.modules):
            if mod_name in existing_graph.modules and existing_graph.modules[mod_name].package != pkg_name:
                owner = existing_graph.modules[mod_name].package
                collisions.append(f"{mod_name} (already owned by {owner!r})")
        if collisions:
            preview = ", ".join(collisions[:8])
            more = f" (+{len(collisions) - 8} more)" if len(collisions) > 8 else ""
            raise ValueError(
                f"Module namespace collision importing {pkg_name!r}: {preview}{more}. "
                "Use --exclude-module or --only-root to disambiguate."
            )

        spec_local_path = layout.local_path
        spec_lean_root = layout.lean_root
        spec_git_rev = _get_git_rev(layout.local_path)

        # Compute tentative spec against staged path first to run cycle check before replacing live clone
        spec = PackageSpec(
            name=pkg_name,
            kind=kind,
            source=source,
            local_path=str(spec_local_path),
            lean_root=str(spec_lean_root),
            roots=layout.roots,
            exclude_modules=list(exclude_modules or []),
            toolchain=layout.toolchain or cfg.toolchain,
            mathlib_rev=layout.mathlib_rev or cfg.mathlib_rev,
            alignment_status=alignment_status,
            alignment_notes=alignment_notes,
            enabled=True,
            imported_at=now_iso(),
            git_rev=spec_git_rev,
        )

        old_packages = list(cfg.packages)
        if existing is not None:
            cfg.packages = [spec if p.name == pkg_name else p for p in cfg.packages]
        else:
            cfg.packages.append(spec)

        graph = scan_workspace(cfg)
        if graph.cycle:
            cfg.packages = old_packages
            raise ValueError(f"Import cycle introduced by {pkg_name!r}: {' -> '.join(graph.cycle)}")

        # Promote staged Git clone into .wb/repos/<pkg_name> only after every guard passes
        if staged_clone_dir is not None and final_clone_dir is not None:
            rel_lean = spec_lean_root.relative_to(staged_clone_dir)
            if final_clone_dir.exists():
                shutil.rmtree(final_clone_dir)
            shutil.move(str(staged_clone_dir), str(final_clone_dir))
            staged_clone_dir = None
            spec.local_path = str(final_clone_dir)
            spec.lean_root = str((final_clone_dir / rel_lean).resolve())
            graph = scan_workspace(cfg)
    except Exception:
        if staged_clone_dir is not None and staged_clone_dir.exists():
            shutil.rmtree(staged_clone_dir, ignore_errors=True)
        raise

    # Clean stale .olean artifacts for any modules dropped during --replace
    if existing is not None:
        old_mods = set(existing_graph.package_modules.get(pkg_name, []))
        new_mods = set(graph.package_modules.get(pkg_name, []))
        _purge_module_artifacts(cfg, sorted(old_mods - new_mods))

    cfg.save()
    sync_vscode_workspace(cfg, graph)
    return spec, graph


def _purge_module_artifacts(cfg: WorkbenchConfig, modules: list[str]) -> None:
    """Remove compiled .olean/.ilean/.meta.json files from .wb/olean for removed modules."""
    olean_root = cfg.olean_dir.resolve()
    for mod in modules:
        rel = Path(*mod.split("."))
        for suffix in (".olean", ".olean.server", ".olean.private", ".ilean", ".meta.json"):
            p = olean_root / rel.with_suffix(suffix)
            p.unlink(missing_ok=True)
        # Clean empty parent directories up to olean_root
        cur = (olean_root / rel).parent
        while cur != olean_root and cur.is_dir():
            try:
                cur.rmdir()
            except OSError:
                break
            cur = cur.parent


def remove_package(cfg: WorkbenchConfig, name: str) -> WorkspaceGraph:
    pkg = cfg.get_package(name)
    if pkg is None:
        raise KeyError(f"Package {name!r} is not registered in this workbench.")
    before_graph = scan_workspace(cfg)
    dropped_mods = list(before_graph.package_modules.get(name, []))
    cfg.packages = [p for p in cfg.packages if p.name != name]
    cfg.save()
    _purge_module_artifacts(cfg, dropped_mods)
    # Remove managed git clone inside .wb/repos/ if applicable (never touch user local directories)
    try:
        lp = Path(pkg.local_path).resolve()
        repos_root = cfg.repos_dir.resolve()
        if lp.parent == repos_root and lp.is_dir():
            shutil.rmtree(lp, ignore_errors=True)
    except OSError:
        pass
    graph = scan_workspace(cfg)
    sync_vscode_workspace(cfg, graph)
    return graph


def sync_vscode_workspace(cfg: WorkbenchConfig, graph: WorkspaceGraph) -> Path:
    """Generate a unified VS Code + Lake umbrella workspace sharing the CI Mathlib cache (zero rebuilds)."""
    ws = cfg.workspace_dir
    ws.mkdir(parents=True, exist_ok=True)

    # 1. Exact lean-toolchain & lake-manifest.json from CI baseline
    tc_src = cfg.base_lean_dir / "lean-toolchain"
    if tc_src.is_file():
        shutil.copyfile(tc_src, ws / "lean-toolchain")
    manifest_src = cfg.base_lean_dir / "lake-manifest.json"
    if manifest_src.is_file():
        shutil.copyfile(manifest_src, ws / "lake-manifest.json")

    # 2. Symlink .lake/packages directly to CI baseline packages (zero Mathlib duplication!)
    ws_lake = ws / ".lake"
    ws_lake.mkdir(parents=True, exist_ok=True)
    ws_pkgs = ws_lake / "packages"
    base_pkgs = cfg.base_lean_dir / ".lake" / "packages"
    if base_pkgs.is_dir():
        if ws_pkgs.is_symlink() or ws_pkgs.exists():
            if ws_pkgs.is_symlink():
                ws_pkgs.unlink()
            elif ws_pkgs.is_dir():
                shutil.rmtree(ws_pkgs)
        os.symlink(base_pkgs.resolve(), ws_pkgs)

    # 2b. Symlink .lake/build/lib/lean -> .wb/olean so Lake & VS Code see compiled .olean/.ilean directly
    ws_build_lib = ws_lake / "build" / "lib"
    ws_build_lib.mkdir(parents=True, exist_ok=True)
    ws_build_lean = ws_build_lib / "lean"
    if ws_build_lean.is_symlink():
        ws_build_lean.unlink()
    elif ws_build_lean.is_dir():
        shutil.rmtree(ws_build_lean)
    os.symlink(cfg.olean_dir.resolve(), ws_build_lean)

    # 3. Incrementally sync symlink source view under workspace/src/
    # NEVER call shutil.rmtree(src_view): preserve any regular files a user may have created in VS Code!
    src_view = ws / "src"
    src_view.mkdir(parents=True, exist_ok=True)

    desired_links: dict[Path, Path] = {}
    all_roots: set[str] = set()
    for mod_name, sm in sorted(graph.modules.items()):
        rel = Path(*mod_name.split(".")).with_suffix(".lean")
        dst = (src_view / rel)
        desired_links[dst] = sm.abs_path
        all_roots.add(mod_name.split(".", 1)[0])

    # Remove stale symlinks only; never touch regular user-authored files
    for dirpath, _dirnames, filenames in os.walk(src_view, topdown=False):
        dp = Path(dirpath)
        for fn in filenames:
            fp = dp / fn
            if fp.is_symlink() and fp not in desired_links:
                fp.unlink(missing_ok=True)
        if dp != src_view:
            try:
                dp.rmdir()
            except OSError:
                pass

    for dst, target in desired_links.items():
        dst.parent.mkdir(parents=True, exist_ok=True)
        if dst.is_symlink():
            try:
                if dst.resolve() == target.resolve():
                    continue
            except OSError:
                pass
            dst.unlink()
            os.symlink(target, dst)
        elif not dst.exists():
            os.symlink(target, dst)
        # If a regular file already exists at dst, preserve it untouched rather than destroying user edits.

    # 4. Write umbrella lakefile.toml with valid top-level [leanOptions] (works for 0, 1, or N libs)
    mathlib_rev = cfg.mathlib_rev or "main"
    lines = [
        'name = "goldbach_workbench"',
        'srcDir = "src"',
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
        f'rev = "{mathlib_rev}"',
        "",
    ]
    for root_name in sorted(all_roots):
        lines.extend(
            [
                "[[lean_lib]]",
                f'name = "{root_name}"',
                "",
            ]
        )
    (ws / "lakefile.toml").write_text("\n".join(lines), encoding="utf-8")

    # 5. Write .vscode/settings.json pointing Lean 4 extension to exact toolchain & merged LEAN_PATH
    vscode_dir = ws / ".vscode"
    vscode_dir.mkdir(parents=True, exist_ok=True)
    base_dirs = discover_base_olean_dirs(cfg.base_lean_dir, cfg.lean_bin)
    lean_path = os.pathsep.join([str(cfg.olean_dir.resolve()), *(str(d) for d in base_dirs)])
    lean_sysroot = str(Path(cfg.lean_bin).resolve().parent.parent)
    settings: dict[str, Any] = {
        "lean4.toolchainPath": lean_sysroot,
        "lean4.serverEnv": {
            "LEAN_PATH": lean_path,
            "ELAN_TOOLCHAIN": cfg.toolchain,
        },
        "files.eol": "\n",
    }
    if cfg.lake_bin:
        settings["lean4.lakePath"] = cfg.lake_bin
    (vscode_dir / "settings.json").write_text(json.dumps(settings, indent=2) + "\n", encoding="utf-8")

    # 6. Also provide a helper shell env script for terminal / WSL / VS Code users
    env_sh = ws / "activate-env.sh"
    toolchain_bin = str(Path(cfg.lean_bin).resolve().parent)
    env_sh.write_text(
        "#!/usr/bin/env bash\n"
        "# Source this file in Linux/WSL to use the merged workbench Lean 4 environment:\n"
        "#   source workspace/activate-env.sh\n"
        f'export PATH="{toolchain_bin}:$PATH"\n'
        f'export LEAN_PATH="{lean_path}"\n'
        f'export ELAN_TOOLCHAIN="{cfg.toolchain}"\n',
        encoding="utf-8",
    )
    try:
        env_sh.chmod(0o755)
    except OSError:
        pass
    return ws
