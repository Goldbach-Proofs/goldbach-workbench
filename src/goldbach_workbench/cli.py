"""Command-line interface for Goldbach Local Formalization Workbench (`gb-workbench`)."""
from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import sys
from pathlib import Path
from typing import Any

from . import __version__
from .auditor import audit_workspace, build_self_contained_audit_slice, run_optional_blind_readback
from .catalog import WorkbenchCatalog
from .compiler import compile_workspace_dag
from .config import WorkbenchConfig, discover_base_olean_dirs, init_workbench
from .exporter import create_paper_project, export_minimal_bundle
from .merger import import_package, remove_package, scan_workspace, sync_vscode_workspace


def _emit_json(obj: Any) -> None:
    print(json.dumps(obj, indent=2, ensure_ascii=False))


def _resolve_targets(cfg: WorkbenchConfig, graph, modules: list[str], package: str | None) -> list[str] | None:
    if modules:
        return modules
    if package:
        if cfg.get_package(package) is None:
            raise KeyError(f"Package {package!r} is not registered")
        return graph.package_modules.get(package, [])
    return None


def cmd_init(args: argparse.Namespace) -> int:
    cfg = init_workbench(
        Path(args.dir),
        Path(args.base),
        toolchain_bin_dir=Path(args.toolchain_bin) if args.toolchain_bin else None,
        lean_bin=args.lean,
        lake_bin=args.lake,
        leck_bin=args.leck,
        leck_worker_bin=args.leck_worker,
        fast_kernel_bin=args.fast_kernel,
        max_parallel=args.max_parallel,
        memory_limit_mb=args.memory_mb,
    )
    graph = scan_workspace(cfg)
    sync_vscode_workspace(cfg, graph)
    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
    if args.json:
        _emit_json(
            {
                "ok": True,
                "workbench_root": str(cfg.workbench_root),
                "base_lean_dir": str(cfg.base_lean_dir),
                "toolchain": cfg.toolchain,
                "mathlib_rev": cfg.mathlib_rev,
                "lean_bin": cfg.lean_bin,
                "leanchecker_bin": cfg.leanchecker_bin,
                "leck_bin": cfg.leck_bin,
                "leck_worker_bin": cfg.leck_worker_bin,
                "fast_kernel_bin": cfg.fast_kernel_bin,
                "max_parallel": cfg.max_parallel,
                "memory_limit_mb": cfg.memory_limit_mb,
            }
        )
    else:
        print(f"Initialized Goldbach Workbench at: {cfg.workbench_root}")
        print(f"  CI Base      : {cfg.base_lean_dir}")
        print(f"  Toolchain    : {cfg.toolchain} ({cfg.lean_version_string})")
        print(f"  Mathlib Rev  : {cfg.mathlib_rev or '(unpinned)'}")
        print(f"  Lean Binary  : {cfg.lean_bin}")
        print(f"  Resources    : max_parallel={cfg.max_parallel}, memory_limit_mb={cfg.memory_limit_mb}")
        print(
            f"  Kernels      : leck={cfg.leck_bin or 'none'} (worker={cfg.leck_worker_bin or 'auto'}), "
            f"fast-lean-kernel={cfg.fast_kernel_bin or 'none'}, leanchecker={cfg.leanchecker_bin or 'none'}"
        )
    return 0


def cmd_doctor(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    base_dirs = discover_base_olean_dirs(cfg.base_lean_dir, cfg.lean_bin)
    mathlib_olean = any((d / "Mathlib.olean").is_file() for d in base_dirs)
    init_olean = any((d / "Init.olean").is_file() for d in base_dirs)
    disk = shutil.disk_usage(cfg.workbench_root)
    mem_gb = 0.0
    if Path("/proc/meminfo").is_file():
        for line in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                mem_gb = int(line.split()[1]) / (1024 * 1024)
                break
    is_wsl = "microsoft" in platform.release().lower()

    info = {
        "workbench_root": str(cfg.workbench_root),
        "platform": platform.platform(),
        "is_wsl": is_wsl,
        "cpu_count": os.cpu_count() or 1,
        "mem_total_gib": round(mem_gb, 1),
        "disk_free_gib": round(disk.free / (1024**3), 1),
        "toolchain": cfg.toolchain,
        "lean_version": cfg.lean_version_string,
        "mathlib_rev": cfg.mathlib_rev,
        "base_olean_dirs_count": len(base_dirs),
        "mathlib_olean_ready": mathlib_olean,
        "init_olean_ready": init_olean,
        "lean_bin_exists": Path(cfg.lean_bin).is_file(),
        "lake_bin_exists": bool(cfg.lake_bin) and Path(cfg.lake_bin).is_file(),
        "leanchecker_ready": bool(cfg.leanchecker_bin) and Path(cfg.leanchecker_bin).is_file(),
        "fast_kernel_ready": bool(cfg.fast_kernel_bin) and Path(cfg.fast_kernel_bin).is_file(),
        "leck_ready": bool(cfg.leck_bin) and Path(cfg.leck_bin).is_file(),
        "leck_worker_ready": bool(cfg.leck_worker_bin) and Path(cfg.leck_worker_bin).is_file(),
        "readback_enabled": cfg.readback.enabled,
    }
    if args.json:
        _emit_json(info)
    else:
        print(f"Goldbach Workbench Doctor ({__version__})")
        for k, v in info.items():
            print(f"  {k:24s}: {v}")
    return 0 if (info["lean_bin_exists"] and info["mathlib_olean_ready"]) else 1


def cmd_import(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    spec, graph = import_package(
        cfg,
        args.source,
        name=args.name,
        kind=args.kind,
        lean_root=Path(args.lean_root) if args.lean_root else None,
        only_roots=args.only_root or None,
        exclude_modules=args.exclude_module or None,
        git_ref=args.ref,
        allow_mismatch=args.allow_mismatch,
        replace=args.replace,
    )
    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
    mods = graph.package_modules.get(spec.name, [])
    if args.json:
        _emit_json({"ok": True, "package": spec.to_dict(), "modules": mods})
    else:
        print(f"Imported [{spec.kind}] {spec.name} ({len(mods)} modules)")
        print(f"  Lean Root : {spec.lean_root}")
        print(f"  Roots     : {', '.join(spec.roots)}")
        print(f"  Alignment : {spec.alignment_status} — {spec.alignment_notes}")
        print(f"  VS Code   : synced {cfg.workspace_dir}")
    return 0


def cmd_remove(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = remove_package(cfg, args.name)
    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
    print(f"Removed package {args.name!r}; remaining modules: {len(graph.modules)}")
    return 0


def cmd_sync(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = scan_workspace(cfg)
    if graph.cycle:
        print(f"ERROR: Import cycle detected: {' -> '.join(graph.cycle)}", file=sys.stderr)
        return 1
    if graph.collisions:
        print(f"ERROR: Module collision detected: {'; '.join(graph.collisions[:8])}", file=sys.stderr)
        return 1
    sync_vscode_workspace(cfg, graph)
    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
    print(
        f"Synced {len(cfg.packages)} package(s), {len(graph.modules)} module(s), "
        f"{len(graph.cross_package_edges)} cross-package edge(s) -> {cfg.workspace_dir}"
    )
    return 0


def cmd_list(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    cat = WorkbenchCatalog(cfg.catalog_path)
    overview = cat.get_overview()
    if args.json:
        _emit_json(overview)
        return 0
    print(f"Workbench: {cfg.workbench_root} ({cfg.toolchain})")
    for p in overview["packages"]:
        print(
            f"  [{p['kind']:7s}] {p['name']:28s}  mods={p['module_count']:3d}  decls={p['decl_count']:4d}  "
            f"align={p['alignment_status']:9s}  roots={','.join(p['roots'])}"
        )
    c = overview["counts"]
    print(
        f"Total: {c['packages']} pkg(s), {c['modules']} module(s), {c['declarations']} decl(s), "
        f"{c['cross_package_edges']} cross-package edge(s), statuses={c['by_status']}"
    )
    return 0


def cmd_build(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = scan_workspace(cfg)
    cat = WorkbenchCatalog(cfg.catalog_path)
    cat.sync_from_graph(cfg, graph)
    targets = _resolve_targets(cfg, graph, args.modules, args.package)

    summary = compile_workspace_dag(
        cfg,
        graph,
        target_modules=targets,
        force=args.force,
        strict_options=args.strict_options,
        max_parallel=args.jobs,
        per_module_timeout_s=args.timeout,
        log_fn=None if args.json else (lambda msg: print(msg, flush=True)),
    )
    cat.record_build(summary)
    sync_vscode_workspace(cfg, graph)
    if args.json:
        _emit_json(summary.to_dict())
    else:
        status = "OK" if summary.ok else "FAILED"
        print(
            f"Build {status}: total={summary.total_modules}, compiled={summary.compiled_count}, "
            f"cache_hits={summary.cache_hits}, failed={summary.failed_count}, "
            f"wall={summary.wall_s:.2f}s, peak_rss={summary.peak_rss_mb:.0f}MiB"
        )
    return 0 if summary.ok else 1


def cmd_audit(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = scan_workspace(cfg)
    cat = WorkbenchCatalog(cfg.catalog_path)
    cat.sync_from_graph(cfg, graph)
    targets = _resolve_targets(cfg, graph, args.modules, args.package)

    report = audit_workspace(
        cfg,
        graph,
        target_modules=targets,
        kernel_engine=args.kernel,
        log_fn=None if args.json else (lambda msg: print(msg, flush=True)),
    )
    cat.record_audit(report)
    if args.json:
        _emit_json(report.to_dict())
    else:
        print(f"Audit summary ({report.wall_s:.2f}s): {report.summary}")
        print(f"Saved report: {cfg.reports_dir / 'latest_audit.json'}")
    return 0 if report.ok else 1


def cmd_slice(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = scan_workspace(cfg)
    data = build_self_contained_audit_slice(graph, args.module, args.decl)
    _emit_json(data)
    return 0


def cmd_readback(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = scan_workspace(cfg)
    res = run_optional_blind_readback(cfg, graph, args.module, args.decl)
    _emit_json(res)
    return 0 if res.get("ok") else 1


def cmd_search(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    cat = WorkbenchCatalog(cfg.catalog_path)
    rows = cat.search_declarations(
        args.query,
        kind=args.kind,
        package=args.package,
        status=args.status,
        public_only=not args.include_private,
        limit=args.limit,
    )
    if args.json:
        _emit_json(rows)
        return 0
    for r in rows:
        print(f"[{r['audit_status']:10s}] {r['kind']:9s} {r['full_name']}  ({r['module']}:{r['line']})")
        print(f"    {r['signature']}")
    print(f"Matched {len(rows)} declaration(s)")
    return 0


def cmd_new_paper(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    paper_dir, pkg_name, graph = create_paper_project(
        cfg,
        args.name,
        module_root=args.root,
        imports=args.imports,
        description=args.desc,
    )
    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
    if args.json:
        _emit_json({"ok": True, "paper": pkg_name, "path": str(paper_dir), "vscode_workspace": str(cfg.workspace_dir)})
    else:
        print(f"Created paper {pkg_name!r} at: {paper_dir}")
        print(f"  Open VS Code at: {cfg.workspace_dir}")
        print(f"  Or source shell: source {cfg.workspace_dir / 'activate-env.sh'}")
    return 0


def cmd_export(args: argparse.Namespace) -> int:
    cfg = WorkbenchConfig.load(Path(args.dir))
    graph = scan_workspace(cfg)
    res = export_minimal_bundle(
        cfg,
        graph,
        args.modules,
        Path(args.out),
        include_oleans=args.include_oleans,
        allow_sorry=args.allow_sorry,
        overwrite=args.overwrite,
    )
    if args.json:
        _emit_json(res)
    else:
        print(
            f"Exported minimal bundle ({res['module_count']} module(s), roots={','.join(res['roots'])}) "
            f"-> {res['output']}"
        )
    return 0


def cmd_serve(args: argparse.Namespace) -> int:
    from .server import serve_workbench

    cfg = WorkbenchConfig.load(Path(args.dir))
    return serve_workbench(cfg, host=args.host, port=args.port)


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="gb-workbench",
        description="Goldbach Local Formalization Workbench (Linux-first, 0 external pip deps, CI-aligned Lean 4)",
    )
    p.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = p.add_subparsers(dest="command", required=True)

    sp = sub.add_parser("init", help="Initialize a local workbench anchored to a CI-aligned Lean+Mathlib base")
    sp.add_argument("--dir", default=".", help="Target workbench directory (default: .)")
    sp.add_argument("--base", required=True, help="CI-aligned Lean project dir (e.g. .../goldbach-proofs/lean)")
    sp.add_argument("--toolchain-bin", default=None, help="Directory containing lean/lake binaries")
    sp.add_argument("--lean", default=None, help="Explicit path to lean binary")
    sp.add_argument("--lake", default=None, help="Explicit path to lake binary")
    sp.add_argument("--leck", default=None, help="Explicit path to leck binary")
    sp.add_argument("--leck-worker", default=None, help="Explicit path to leck-worker binary")
    sp.add_argument("--fast-kernel", default=None, help="Explicit path to fast-lean-kernel binary")
    sp.add_argument("--max-parallel", type=int, default=None, help="Max concurrent lean compilations")
    sp.add_argument("--memory-mb", type=int, default=None, help="Total memory budget (MiB) for build waves (auto-detected if omitted)")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_init)

    sp = sub.add_parser("doctor", help="Inspect host Linux environment, toolchain, Mathlib cache, and verifiers")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_doctor)

    sp = sub.add_parser("import", help="Import and merge a local Lean project or Git repository")
    sp.add_argument("source", help="Local directory path or Git URL")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--name", default=None, help="Package display name")
    sp.add_argument("--kind", choices=["library", "paper"], default="library")
    sp.add_argument("--lean-root", default=None, help="Explicit Lean source root inside package")
    sp.add_argument("--only-root", action="append", default=[], help="Restrict to specific top-level module root(s)")
    sp.add_argument("--exclude-module", action="append", default=[], help="Exclude specific module or prefix")
    sp.add_argument("--ref", default=None, help="Git branch/tag when cloning a URL")
    sp.add_argument("--allow-mismatch", action="store_true", help="Allow importing even if toolchain/Mathlib differs")
    sp.add_argument("--replace", action="store_true", help="Replace existing package with the same name")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_import)

    sp = sub.add_parser("remove", help="Remove a registered package from the workbench")
    sp.add_argument("name")
    sp.add_argument("--dir", default=".")
    sp.set_defaults(func=cmd_remove)

    sp = sub.add_parser("sync", help="Re-scan all packages, update SQLite catalog, and refresh VS Code workspace")
    sp.add_argument("--dir", default=".")
    sp.set_defaults(func=cmd_sync)

    sp = sub.add_parser("list", help="List merged libraries, papers, and status summary")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_list)

    sp = sub.add_parser("build", help="Build all or target modules in parallel DAG order with content cache")
    sp.add_argument("modules", nargs="*", help="Optional target module(s); builds transitive dependencies")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--package", default=None, help="Build all modules of a specific package")
    sp.add_argument("--force", action="store_true", help="Ignore content-addressed .olean cache")
    sp.add_argument("--strict-options", action="store_true", help="Enable -DautoImplicit=false -DrelaxedAutoImplicit=false")
    sp.add_argument("-j", "--jobs", type=int, default=None, help="Override max parallel lean processes")
    sp.add_argument("--timeout", type=float, default=600.0, help="Per-module compile timeout in seconds")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_build)

    sp = sub.add_parser("audit", help="Run authoritative Lean Env full-constant axiom audit + optional independent kernel replay")
    sp.add_argument("modules", nargs="*", help="Optional target module(s)")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--package", default=None)
    sp.add_argument("--kernel", choices=["none", "leck", "fast-lean-kernel", "leanchecker"], default="none")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_audit)

    sp = sub.add_parser("slice", help="Print deterministic self-contained audit slice (0 AI)")
    sp.add_argument("module")
    sp.add_argument("--decl", default=None)
    sp.add_argument("--dir", default=".")
    sp.set_defaults(func=cmd_slice)

    sp = sub.add_parser("readback", help="Run optional blind NL read-back (requires user-configured endpoint)")
    sp.add_argument("module")
    sp.add_argument("decl")
    sp.add_argument("--dir", default=".")
    sp.set_defaults(func=cmd_readback)

    sp = sub.add_parser("search", help="Search merged declarations by name, signature, or docstring (0 AI)")
    sp.add_argument("query", nargs="?", default="")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--kind", default=None)
    sp.add_argument("--package", default=None)
    sp.add_argument("--status", default=None)
    sp.add_argument("--include-private", action="store_true")
    sp.add_argument("--limit", type=int, default=50)
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_search)

    sp = sub.add_parser("new-paper", help="Scaffold a new paper project wired to merged libraries")
    sp.add_argument("name")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--root", default=None, help="Lean top-level module root (CamelCase)")
    sp.add_argument("--import", dest="imports", action="append", default=[], help="Initial merged module(s) to import")
    sp.add_argument("--desc", default="", help="Short paper description")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_new_paper)

    sp = sub.add_parser("export", help="Export minimal transitive closure bundle (.tar.gz or directory)")
    sp.add_argument("modules", nargs="+", help="Target module(s) to export")
    sp.add_argument("--out", required=True, help="Output .tar.gz file or directory path")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--include-oleans", action="store_true", help="Bundle precompiled .olean artifacts")
    sp.add_argument("--allow-sorry", action="store_true", help="Allow exporting draft bundles containing sorry/error flags")
    sp.add_argument("--overwrite", action="store_true", help="Allow overwriting an existing output directory")
    sp.add_argument("--json", action="store_true")
    sp.set_defaults(func=cmd_export)

    sp = sub.add_parser("serve", help="Start the local offline Web Formalization Workbench")
    sp.add_argument("--dir", default=".")
    sp.add_argument("--host", default="127.0.0.1")
    sp.add_argument("--port", type=int, default=8765)
    sp.set_defaults(func=cmd_serve)

    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except Exception as exc:
        if getattr(args, "json", False):
            _emit_json({"ok": False, "error": str(exc)})
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1
