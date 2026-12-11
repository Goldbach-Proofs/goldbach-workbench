"""Zero-dependency local HTTP workbench server (Python stdlib ThreadingHTTPServer, 100% offline)."""
from __future__ import annotations

import json
import threading
import uuid
from dataclasses import dataclass, field
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, urlparse

from . import __version__
from .auditor import audit_workspace, build_self_contained_audit_slice, run_optional_blind_readback
from .catalog import WorkbenchCatalog
from .compiler import compile_workspace_dag
from .config import WorkbenchConfig, now_iso
from .exporter import create_paper_project, export_minimal_bundle
from .merger import import_package, remove_package, scan_workspace, sync_vscode_workspace

WEB_INDEX_PATH = Path(__file__).resolve().parent / "web" / "index.html"


@dataclass
class BackgroundJob:
    job_id: str
    kind: str  # build | audit
    status: str = "running"  # running | ok | failed
    started_at: str = ""
    finished_at: str = ""
    logs: list[str] = field(default_factory=list)
    result: dict[str, Any] = field(default_factory=dict)
    error: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "job_id": self.job_id,
            "kind": self.kind,
            "status": self.status,
            "started_at": self.started_at,
            "finished_at": self.finished_at,
            "logs": self.logs[-500:],
            "result": self.result,
            "error": self.error,
        }


class WorkbenchAppState:
    def __init__(self, workbench_root: Path) -> None:
        self.workbench_root = workbench_root.resolve()
        self.lock = threading.RLock()
        self.jobs: dict[str, BackgroundJob] = {}
        self.job_order: list[str] = []

    def load_cfg(self) -> WorkbenchConfig:
        return WorkbenchConfig.load(self.workbench_root)

    def start_job(self, kind: str, fn) -> BackgroundJob:
        jid = uuid.uuid4().hex[:12]
        job = BackgroundJob(job_id=jid, kind=kind, status="running", started_at=now_iso())
        with self.lock:
            self.jobs[jid] = job
            self.job_order.insert(0, jid)
            if len(self.job_order) > 40:
                old = self.job_order.pop()
                self.jobs.pop(old, None)

        def _append_log(line: str) -> None:
            with self.lock:
                job.logs.append(line)

        def _runner() -> None:
            try:
                res = fn(_append_log)
                with self.lock:
                    job.result = res
                    job.status = "ok" if res.get("ok", True) else "failed"
                    job.finished_at = now_iso()
            except Exception as exc:
                with self.lock:
                    job.status = "failed"
                    job.error = str(exc)
                    job.logs.append(f"[ERROR] {exc}")
                    job.finished_at = now_iso()

        t = threading.Thread(target=_runner, daemon=True)
        t.start()
        return job


def _make_handler(state: WorkbenchAppState) -> type[BaseHTTPRequestHandler]:
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            # Keep terminal output quiet and clean
            pass

        def _send_json(self, payload: Any, status: int = HTTPStatus.OK) -> None:
            raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)

        def _send_html(self, path: Path) -> None:
            raw = path.read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(raw)

        def _read_json_body(self) -> dict[str, Any]:
            length = int(self.headers.get("Content-Length", "0") or "0")
            if length <= 0:
                return {}
            if length > 2 * 1024 * 1024:
                raise ValueError("Request body exceeds 2 MiB")
            raw = self.rfile.read(length)
            data = json.loads(raw.decode("utf-8"))
            if not isinstance(data, dict):
                raise ValueError("JSON body must be an object")
            return data

        def do_GET(self) -> None:  # noqa: N802
            parsed = urlparse(self.path)
            qs = parse_qs(parsed.query)
            try:
                if parsed.path in ("/", "/index.html"):
                    self._send_html(WEB_INDEX_PATH)
                    return

                if parsed.path == "/health":
                    self._send_json({"status": "ok", "version": __version__})
                    return

                cfg = state.load_cfg()
                cat = WorkbenchCatalog(cfg.catalog_path)

                if parsed.path == "/api/overview":
                    ov = cat.get_overview()
                    ov["meta"] = {
                        "version": __version__,
                        "workbench_root": str(cfg.workbench_root),
                        "workspace_dir": str(cfg.workspace_dir),
                        "activate_script": str(cfg.workspace_dir / "activate-env.sh"),
                        "base_lean_dir": str(cfg.base_lean_dir),
                        "toolchain": cfg.toolchain,
                        "lean_version": cfg.lean_version_string,
                        "mathlib_rev": cfg.mathlib_rev,
                        "allowed_axioms": cfg.allowed_axioms,
                        "leanchecker_ready": bool(cfg.leanchecker_bin),
                        "fast_kernel_ready": bool(cfg.fast_kernel_bin),
                        "leck_ready": bool(cfg.leck_bin),
                        "readback_enabled": cfg.readback.enabled,
                    }
                    self._send_json(ov)
                    return

                if parsed.path == "/api/modules":
                    pkg = qs.get("package", [None])[0]
                    self._send_json({"modules": cat.list_modules(package=pkg or None)})
                    return

                if parsed.path == "/api/search":
                    q = qs.get("q", [""])[0]
                    kind = qs.get("kind", [None])[0] or None
                    pkg = qs.get("package", [None])[0] or None
                    st = qs.get("status", [None])[0] or None
                    limit = int(qs.get("limit", ["100"])[0])
                    rows = cat.search_declarations(q, kind=kind, package=pkg, status=st, limit=limit)
                    self._send_json({"declarations": rows})
                    return

                if parsed.path == "/api/graph":
                    pkg = qs.get("package", [None])[0] or None
                    self._send_json(cat.get_graph_payload(package=pkg))
                    return

                if parsed.path == "/api/slice":
                    mod = qs.get("module", [""])[0]
                    decl = qs.get("decl", [None])[0] or None
                    if not mod:
                        self._send_json({"error": "missing `module` query param"}, HTTPStatus.BAD_REQUEST)
                        return
                    graph = scan_workspace(cfg)
                    self._send_json(build_self_contained_audit_slice(graph, mod, decl))
                    return

                if parsed.path == "/api/jobs":
                    with state.lock:
                        items = [state.jobs[jid].to_dict() for jid in state.job_order if jid in state.jobs]
                    self._send_json({"jobs": items})
                    return

                if parsed.path.startswith("/api/jobs/"):
                    jid = parsed.path.removeprefix("/api/jobs/").strip("/")
                    with state.lock:
                        job = state.jobs.get(jid)
                    if job is None:
                        self._send_json({"error": "job not found"}, HTTPStatus.NOT_FOUND)
                        return
                    self._send_json(job.to_dict())
                    return

                self._send_json({"error": "not found"}, HTTPStatus.NOT_FOUND)
            except Exception as exc:
                self._send_json({"error": str(exc)}, HTTPStatus.BAD_REQUEST)

        def do_POST(self) -> None:  # noqa: N802
            parsed = urlparse(self.path)
            try:
                body = self._read_json_body()
                cfg = state.load_cfg()

                if parsed.path == "/api/sync":
                    graph = scan_workspace(cfg)
                    if graph.cycle:
                        self._send_json({"ok": False, "error": f"Cyclic import: {' -> '.join(graph.cycle)}"}, HTTPStatus.CONFLICT)
                        return
                    sync_vscode_workspace(cfg, graph)
                    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
                    self._send_json({"ok": True, "modules": len(graph.modules), "cross_edges": len(graph.cross_package_edges)})
                    return

                if parsed.path == "/api/import":
                    source = str(body.get("source") or "").strip()
                    if not source:
                        self._send_json({"ok": False, "error": "`source` is required"}, HTTPStatus.BAD_REQUEST)
                        return
                    spec, graph = import_package(
                        cfg,
                        source,
                        name=(str(body["name"]).strip() if body.get("name") else None),
                        kind=str(body.get("kind") or "library"),
                        lean_root=(Path(body["lean_root"]) if body.get("lean_root") else None),
                        only_roots=[str(x).strip() for x in (body.get("only_roots") or []) if str(x).strip()] or None,
                        exclude_modules=[str(x).strip() for x in (body.get("exclude_modules") or []) if str(x).strip()] or None,
                        git_ref=(str(body["ref"]).strip() if body.get("ref") else None),
                        allow_mismatch=bool(body.get("allow_mismatch", False)),
                        replace=bool(body.get("replace", False)),
                    )
                    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
                    self._send_json({"ok": True, "package": spec.to_dict(), "module_count": len(graph.package_modules.get(spec.name, []))})
                    return

                if parsed.path == "/api/remove":
                    name = str(body.get("name") or "").strip()
                    if not name:
                        self._send_json({"ok": False, "error": "`name` is required"}, HTTPStatus.BAD_REQUEST)
                        return
                    graph = remove_package(cfg, name)
                    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
                    self._send_json({"ok": True, "remaining_modules": len(graph.modules)})
                    return

                if parsed.path == "/api/new-paper":
                    name = str(body.get("name") or "").strip()
                    if not name:
                        self._send_json({"ok": False, "error": "`name` is required"}, HTTPStatus.BAD_REQUEST)
                        return
                    paper_dir, pkg_name, graph = create_paper_project(
                        cfg,
                        name,
                        module_root=(str(body["module_root"]).strip() if body.get("module_root") else None),
                        imports=[str(x).strip() for x in (body.get("imports") or []) if str(x).strip()],
                        description=str(body.get("description") or ""),
                    )
                    WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, graph)
                    self._send_json({"ok": True, "paper": pkg_name, "path": str(paper_dir), "workspace_dir": str(cfg.workspace_dir)})
                    return

                if parsed.path == "/api/build":
                    modules = [str(x) for x in (body.get("modules") or []) if str(x).strip()]
                    pkg = str(body.get("package") or "").strip() or None
                    force = bool(body.get("force", False))
                    strict_opts = bool(body.get("strict_options", False))
                    jobs_n = int(body["jobs"]) if body.get("jobs") else None

                    def _do_build(log_fn) -> dict[str, Any]:
                        c = state.load_cfg()
                        g = scan_workspace(c)
                        cat = WorkbenchCatalog(c.catalog_path)
                        cat.sync_from_graph(c, g)
                        targets = modules if modules else (g.package_modules.get(pkg, []) if pkg else None)
                        summary = compile_workspace_dag(
                            c,
                            g,
                            target_modules=targets,
                            force=force,
                            strict_options=strict_opts,
                            max_parallel=jobs_n,
                            log_fn=log_fn,
                        )
                        cat.record_build(summary)
                        sync_vscode_workspace(c, g)
                        return summary.to_dict()

                    job = state.start_job("build", _do_build)
                    self._send_json({"ok": True, "job_id": job.job_id}, HTTPStatus.ACCEPTED)
                    return

                if parsed.path == "/api/audit":
                    modules = [str(x) for x in (body.get("modules") or []) if str(x).strip()]
                    pkg = str(body.get("package") or "").strip() or None
                    kernel = str(body.get("kernel") or "none")

                    def _do_audit(log_fn) -> dict[str, Any]:
                        c = state.load_cfg()
                        g = scan_workspace(c)
                        cat = WorkbenchCatalog(c.catalog_path)
                        cat.sync_from_graph(c, g)
                        targets = modules if modules else (g.package_modules.get(pkg, []) if pkg else None)
                        rep = audit_workspace(c, g, target_modules=targets, kernel_engine=kernel, log_fn=log_fn)
                        cat.record_audit(rep)
                        return rep.to_dict()

                    job = state.start_job("audit", _do_audit)
                    self._send_json({"ok": True, "job_id": job.job_id}, HTTPStatus.ACCEPTED)
                    return

                if parsed.path == "/api/export":
                    modules = [str(x).strip() for x in (body.get("modules") or []) if str(x).strip()]
                    if not modules:
                        self._send_json({"ok": False, "error": "`modules` list is required"}, HTTPStatus.BAD_REQUEST)
                        return
                    out_raw = str(body.get("out") or "").strip()
                    if not out_raw:
                        slug = modules[0].replace(".", "_")
                        out_path = cfg.reports_dir / f"bundle_{slug}.tar.gz"
                    else:
                        out_path = Path(out_raw)
                    graph = scan_workspace(cfg)
                    res = export_minimal_bundle(
                        cfg,
                        graph,
                        modules,
                        out_path,
                        include_oleans=bool(body.get("include_oleans", False)),
                    )
                    self._send_json(res)
                    return

                if parsed.path == "/api/readback":
                    mod = str(body.get("module") or "").strip()
                    decl = str(body.get("decl") or "").strip()
                    graph = scan_workspace(cfg)
                    self._send_json(run_optional_blind_readback(cfg, graph, mod, decl))
                    return

                self._send_json({"error": "not found"}, HTTPStatus.NOT_FOUND)
            except Exception as exc:
                self._send_json({"ok": False, "error": str(exc)}, HTTPStatus.BAD_REQUEST)

    return Handler


def create_server(cfg: WorkbenchConfig, *, host: str = "127.0.0.1", port: int = 8765) -> ThreadingHTTPServer:
    state = WorkbenchAppState(cfg.workbench_root)
    return ThreadingHTTPServer((host, port), _make_handler(state))


def serve_workbench(cfg: WorkbenchConfig, *, host: str = "127.0.0.1", port: int = 8765) -> int:
    server = create_server(cfg, host=host, port=port)
    print(f"Goldbach Local Formalization Workbench v{__version__}", flush=True)
    print(f"  URL       : http://{host}:{port}/", flush=True)
    print(f"  Workbench : {cfg.workbench_root}", flush=True)
    print(f"  VS Code   : {cfg.workspace_dir}", flush=True)
    print(f"  Toolchain : {cfg.toolchain} (Mathlib {cfg.mathlib_rev[:12]})", flush=True)
    print("  Mode      : 100% Local Offline / 0-AI Deterministic Core", flush=True)
    print("Press Ctrl+C to stop.", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopping workbench server...", flush=True)
    finally:
        server.server_close()
    return 0
