"""SQLite WAL local catalog for merged packages, modules, declarations, DAG edges, builds, and audits."""
from __future__ import annotations

import json
import sqlite3
from pathlib import Path
from typing import Any

from .auditor import AuditReport, check_olean_freshness
from .compiler import DagBuildSummary
from .config import WorkbenchConfig, now_iso
from .merger import WorkspaceGraph

SCHEMA_SQL = """
PRAGMA journal_mode=WAL;
PRAGMA synchronous=NORMAL;

CREATE TABLE IF NOT EXISTS packages (
    name TEXT PRIMARY KEY,
    kind TEXT NOT NULL,
    source TEXT NOT NULL,
    local_path TEXT NOT NULL,
    lean_root TEXT NOT NULL,
    roots_json TEXT NOT NULL,
    toolchain TEXT NOT NULL,
    mathlib_rev TEXT NOT NULL,
    alignment_status TEXT NOT NULL,
    alignment_notes TEXT NOT NULL,
    git_rev TEXT NOT NULL,
    enabled INTEGER NOT NULL,
    imported_at TEXT NOT NULL,
    module_count INTEGER NOT NULL DEFAULT 0,
    decl_count INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS modules (
    module TEXT PRIMARY KEY,
    package TEXT NOT NULL,
    relpath TEXT NOT NULL,
    abs_path TEXT NOT NULL,
    source_sha256 TEXT NOT NULL,
    cache_key TEXT NOT NULL,
    size_bytes INTEGER NOT NULL,
    line_count INTEGER NOT NULL,
    has_sorry INTEGER NOT NULL,
    static_flags_json TEXT NOT NULL,
    build_ok INTEGER,
    build_cache_hit INTEGER DEFAULT 0,
    build_wall_s REAL DEFAULT 0.0,
    peak_rss_mb REAL DEFAULT 0.0,
    olean_bytes INTEGER DEFAULT 0,
    build_error TEXT DEFAULT '',
    audit_status TEXT DEFAULT 'UNBUILT',
    direct_axioms_json TEXT DEFAULT '[]',
    forbidden_axioms_json TEXT DEFAULT '[]',
    kernel_engine TEXT DEFAULT '',
    kernel_verdict TEXT DEFAULT '',
    updated_at TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS declarations (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    full_name TEXT NOT NULL,
    short_name TEXT NOT NULL,
    kind TEXT NOT NULL,
    visibility TEXT NOT NULL,
    module TEXT NOT NULL,
    package TEXT NOT NULL,
    line INTEGER NOT NULL,
    end_line INTEGER NOT NULL,
    signature TEXT NOT NULL,
    body TEXT NOT NULL DEFAULT '',
    docstring TEXT NOT NULL,
    has_sorry INTEGER NOT NULL,
    nat_sub_risk INTEGER NOT NULL,
    audit_status TEXT DEFAULT 'UNBUILT',
    axioms_json TEXT DEFAULT '[]',
    UNIQUE(module, full_name, line)
);

CREATE INDEX IF NOT EXISTS idx_decl_name ON declarations(full_name);
CREATE INDEX IF NOT EXISTS idx_decl_module ON declarations(module);
CREATE INDEX IF NOT EXISTS idx_decl_pkg ON declarations(package);

CREATE TABLE IF NOT EXISTS edges (
    src_module TEXT NOT NULL,
    dst_module TEXT NOT NULL,
    edge_kind TEXT NOT NULL,
    cross_package INTEGER NOT NULL,
    PRIMARY KEY(src_module, dst_module, edge_kind)
);
"""


class WorkbenchCatalog:
    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        with self._connect() as conn:
            conn.executescript(SCHEMA_SQL)
            # Lightweight forward migration for existing DBs lacking `declarations.body`
            cols = {row[1] for row in conn.execute("PRAGMA table_info(declarations)")}
            if "body" not in cols:
                conn.execute("ALTER TABLE declarations ADD COLUMN body TEXT NOT NULL DEFAULT ''")

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.db_path), timeout=30.0)
        conn.row_factory = sqlite3.Row
        return conn

    def sync_from_graph(self, cfg: WorkbenchConfig, graph: WorkspaceGraph) -> None:
        """Synchronize packages, modules, declarations, and edges while preserving valid build/audit state."""
        ts = now_iso()
        with self._connect() as conn:
            # Preserve existing build/audit status when cache_key matches
            prev_mods: dict[str, dict[str, Any]] = {}
            for row in conn.execute(
                "SELECT module, cache_key, build_ok, build_cache_hit, build_wall_s, peak_rss_mb, "
                "olean_bytes, build_error, audit_status, direct_axioms_json, forbidden_axioms_json, "
                "kernel_engine, kernel_verdict FROM modules"
            ):
                prev_mods[row["module"]] = dict(row)

            prev_decl_audit: dict[tuple[str, str], tuple[str, str]] = {}
            for row in conn.execute("SELECT module, full_name, audit_status, axioms_json FROM declarations"):
                prev_decl_audit[(row["module"], row["full_name"])] = (row["audit_status"], row["axioms_json"])

            conn.execute("DELETE FROM packages")
            conn.execute("DELETE FROM modules")
            conn.execute("DELETE FROM declarations")
            conn.execute("DELETE FROM edges")

            for pkg in cfg.packages:
                mods = graph.package_modules.get(pkg.name, [])
                decl_cnt = sum(len(graph.modules[m].declarations) for m in mods if m in graph.modules)
                conn.execute(
                    "INSERT INTO packages VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (
                        pkg.name,
                        pkg.kind,
                        pkg.source,
                        pkg.local_path,
                        pkg.lean_root,
                        json.dumps(pkg.roots),
                        pkg.toolchain,
                        pkg.mathlib_rev,
                        pkg.alignment_status,
                        pkg.alignment_notes,
                        pkg.git_rev,
                        1 if pkg.enabled else 0,
                        pkg.imported_at,
                        len(mods),
                        decl_cnt,
                    ),
                )

            for mod_name, sm in sorted(graph.modules.items()):
                ck = graph.cache_keys.get(mod_name, "")
                prev = prev_mods.get(mod_name)
                same_ck = prev is not None and prev["cache_key"] == ck and ck != ""
                fresh_state, _ = check_olean_freshness(cfg, graph, mod_name)

                if same_ck and fresh_state == "FRESH":
                    build_ok = prev["build_ok"]
                    build_cache_hit = prev["build_cache_hit"]
                    build_wall_s = prev["build_wall_s"]
                    peak_rss_mb = prev["peak_rss_mb"]
                    olean_bytes = prev["olean_bytes"]
                    build_error = prev["build_error"]
                    audit_status = prev["audit_status"]
                    direct_axioms_json = prev["direct_axioms_json"]
                    forbidden_axioms_json = prev["forbidden_axioms_json"]
                    kernel_engine = prev["kernel_engine"]
                    kernel_verdict = prev["kernel_verdict"]
                elif same_ck and prev["build_ok"] == 0:
                    # Preserve recent compile failure & diagnostic until source actually changes
                    build_ok = 0
                    build_cache_hit = 0
                    build_wall_s = prev["build_wall_s"]
                    peak_rss_mb = prev["peak_rss_mb"]
                    olean_bytes = 0
                    build_error = prev["build_error"]
                    audit_status = "BUILD_FAILED"
                    direct_axioms_json = "[]"
                    forbidden_axioms_json = "[]"
                    kernel_engine = ""
                    kernel_verdict = ""
                else:
                    build_ok = None
                    build_cache_hit = 0
                    build_wall_s = 0.0
                    peak_rss_mb = 0.0
                    olean_bytes = 0
                    build_error = ""
                    audit_status = "STALE" if fresh_state == "STALE" else "UNBUILT"
                    direct_axioms_json = "[]"
                    forbidden_axioms_json = "[]"
                    kernel_engine = ""
                    kernel_verdict = ""

                conn.execute(
                    "INSERT INTO modules VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                    (
                        mod_name,
                        sm.package,
                        sm.relpath,
                        str(sm.abs_path),
                        sm.source_sha256,
                        ck,
                        sm.size_bytes,
                        sm.line_count,
                        1 if sm.has_sorry else 0,
                        json.dumps([f.to_dict() for f in sm.static_flags], ensure_ascii=False),
                        build_ok,
                        build_cache_hit,
                        build_wall_s,
                        peak_rss_mb,
                        olean_bytes,
                        build_error,
                        audit_status,
                        direct_axioms_json,
                        forbidden_axioms_json,
                        kernel_engine,
                        kernel_verdict,
                        ts,
                    ),
                )

                for d in sm.declarations:
                    if same_ck and fresh_state == "FRESH" and (mod_name, d.full_name) in prev_decl_audit:
                        d_status, d_axioms = prev_decl_audit[(mod_name, d.full_name)]
                    else:
                        d_status = "OPEN_SORRY" if d.has_sorry else ("STALE" if fresh_state == "STALE" else "UNBUILT")
                        d_axioms = "[]"
                    conn.execute(
                        "INSERT INTO declarations "
                        "(full_name, short_name, kind, visibility, module, package, line, end_line, "
                        "signature, body, docstring, has_sorry, nat_sub_risk, audit_status, axioms_json) "
                        "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        (
                            d.full_name,
                            d.short_name,
                            d.kind,
                            d.visibility,
                            mod_name,
                            sm.package,
                            d.line,
                            d.end_line,
                            d.signature,
                            d.body,
                            d.docstring,
                            1 if d.has_sorry else 0,
                            1 if d.nat_sub_risk else 0,
                            d_status,
                            d_axioms,
                        ),
                    )

                for dep in graph.workspace_deps.get(mod_name, []):
                    cross = 1 if graph.modules[dep].package != sm.package else 0
                    conn.execute(
                        "INSERT OR IGNORE INTO edges VALUES (?,?,?,?)",
                        (mod_name, dep, "workspace", cross),
                    )
                for dep in graph.base_deps.get(mod_name, []):
                    conn.execute(
                        "INSERT OR IGNORE INTO edges VALUES (?,?,?,?)",
                        (mod_name, dep, "base", 0),
                    )
                for dep in graph.missing_deps.get(mod_name, []):
                    conn.execute(
                        "INSERT OR IGNORE INTO edges VALUES (?,?,?,?)",
                        (mod_name, dep, "missing", 0),
                    )

    def record_build(self, summary: DagBuildSummary) -> None:
        ts = now_iso()
        with self._connect() as conn:
            for mod, res in summary.results.items():
                conn.execute(
                    "UPDATE modules SET build_ok=?, build_cache_hit=?, build_wall_s=?, peak_rss_mb=?, "
                    "olean_bytes=?, build_error=?, updated_at=? WHERE module=?",
                    (
                        1 if res.ok else 0,
                        1 if res.cache_hit else 0,
                        res.wall_s,
                        res.peak_rss_mb,
                        res.olean_bytes,
                        res.diagnostic[:1500] if not res.ok else "",
                        ts,
                        mod,
                    ),
                )
                if not res.ok:
                    conn.execute("UPDATE modules SET audit_status='BUILD_FAILED' WHERE module=?", (mod,))

    def record_audit(self, report: AuditReport) -> None:
        ts = now_iso()
        with self._connect() as conn:
            for mod, mr in report.modules.items():
                conn.execute(
                    "UPDATE modules SET audit_status=?, direct_axioms_json=?, forbidden_axioms_json=?, "
                    "kernel_engine=?, kernel_verdict=?, updated_at=? WHERE module=?",
                    (
                        mr.status,
                        json.dumps(mr.direct_axioms),
                        json.dumps(mr.forbidden_axioms),
                        mr.kernel_engine,
                        mr.kernel_verdict,
                        ts,
                        mod,
                    ),
                )
                for dr in mr.decl_results:
                    conn.execute(
                        "UPDATE declarations SET audit_status=?, axioms_json=? WHERE module=? AND full_name=?",
                        (dr.status, json.dumps(dr.axioms), mod, dr.full_name),
                    )

    def get_overview(self) -> dict[str, Any]:
        with self._connect() as conn:
            pkgs = [dict(r) for r in conn.execute("SELECT * FROM packages ORDER BY kind DESC, name ASC")]
            for p in pkgs:
                p["roots"] = json.loads(p.pop("roots_json", "[]"))
                p["enabled"] = bool(p["enabled"])

            mod_total = conn.execute("SELECT COUNT(*) FROM modules").fetchone()[0]
            decl_total = conn.execute("SELECT COUNT(*) FROM declarations").fetchone()[0]
            thm_total = conn.execute(
                "SELECT COUNT(*) FROM declarations WHERE kind IN ('theorem','lemma') AND visibility != 'private'"
            ).fetchone()[0]
            cross_edges = conn.execute(
                "SELECT COUNT(*) FROM edges WHERE edge_kind='workspace' AND cross_package=1"
            ).fetchone()[0]
            missing_edges = conn.execute("SELECT COUNT(*) FROM edges WHERE edge_kind='missing'").fetchone()[0]

            status_counts: dict[str, int] = {}
            for r in conn.execute("SELECT audit_status, COUNT(*) AS c FROM modules GROUP BY audit_status"):
                status_counts[r["audit_status"]] = r["c"]

            return {
                "packages": pkgs,
                "counts": {
                    "packages": len(pkgs),
                    "libraries": sum(1 for p in pkgs if p["kind"] == "library"),
                    "papers": sum(1 for p in pkgs if p["kind"] == "paper"),
                    "modules": mod_total,
                    "declarations": decl_total,
                    "public_theorems": thm_total,
                    "cross_package_edges": cross_edges,
                    "missing_imports": missing_edges,
                    "by_status": status_counts,
                },
            }

    def list_modules(self, package: str | None = None) -> list[dict[str, Any]]:
        with self._connect() as conn:
            if package:
                rows = conn.execute("SELECT * FROM modules WHERE package=? ORDER BY module", (package,))
            else:
                rows = conn.execute("SELECT * FROM modules ORDER BY package, module")
            out = []
            for r in rows:
                d = dict(r)
                d["has_sorry"] = bool(d["has_sorry"])
                d["static_flags"] = json.loads(d.pop("static_flags_json", "[]"))
                d["direct_axioms"] = json.loads(d.pop("direct_axioms_json", "[]"))
                d["forbidden_axioms"] = json.loads(d.pop("forbidden_axioms_json", "[]"))
                out.append(d)
            return out

    def search_declarations(
        self,
        query: str = "",
        *,
        kind: str | None = None,
        package: str | None = None,
        status: str | None = None,
        public_only: bool = True,
        limit: int = 100,
    ) -> list[dict[str, Any]]:
        clauses: list[str] = []
        params: list[Any] = []
        if public_only:
            clauses.append("visibility != 'private'")
        if kind:
            clauses.append("kind = ?")
            params.append(kind)
        if package:
            clauses.append("package = ?")
            params.append(package)
        if status:
            clauses.append("audit_status = ?")
            params.append(status)

        def _escape_like(val: str) -> str:
            return val.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")

        tokens = [t.strip() for t in query.split() if t.strip()]
        for tok in tokens:
            like = f"%{_escape_like(tok)}%"
            clauses.append(
                "(full_name LIKE ? ESCAPE '\\' OR signature LIKE ? ESCAPE '\\' "
                "OR docstring LIKE ? ESCAPE '\\' OR module LIKE ? ESCAPE '\\')"
            )
            params.extend([like, like, like, like])

        where = ("WHERE " + " AND ".join(clauses)) if clauses else ""
        q_norm = query.strip()
        order_params: list[Any] = []
        if q_norm:
            q_esc = f"%{_escape_like(q_norm)}%"
            order_sql = (
                "ORDER BY "
                "CASE "
                "WHEN lower(short_name) = lower(?) OR lower(full_name) = lower(?) THEN 0 "
                "WHEN lower(full_name) LIKE lower(?) ESCAPE '\\' THEN 1 "
                "WHEN lower(signature) LIKE lower(?) ESCAPE '\\' THEN 2 "
                "ELSE 3 END, "
                "CASE WHEN kind IN ('theorem','lemma') THEN 0 ELSE 1 END, "
                "full_name ASC"
            )
            order_params = [q_norm, q_norm, q_esc, q_esc]
        else:
            order_sql = "ORDER BY CASE WHEN kind IN ('theorem','lemma') THEN 0 ELSE 1 END, full_name ASC"
        sql = f"SELECT * FROM declarations {where} {order_sql} LIMIT ?"
        params.extend(order_params)
        params.append(max(1, min(limit, 500)))
        with self._connect() as conn:
            out = []
            for r in conn.execute(sql, params):
                d = dict(r)
                d["has_sorry"] = bool(d["has_sorry"])
                d["nat_sub_risk"] = bool(d["nat_sub_risk"])
                d["axioms"] = json.loads(d.pop("axioms_json", "[]"))
                out.append(d)
            return out

    def get_graph_payload(self, package: str | None = None) -> dict[str, Any]:
        with self._connect() as conn:
            if package:
                # Include all modules of `package` plus their direct workspace dependencies
                mod_rows = conn.execute("SELECT * FROM modules WHERE package=?", (package,)).fetchall()
                seed = {r["module"] for r in mod_rows}
                dep_rows = conn.execute(
                    "SELECT src_module, dst_module, edge_kind, cross_package FROM edges WHERE edge_kind='workspace'"
                ).fetchall()
                keep = set(seed)
                changed = True
                while changed:
                    changed = False
                    for e in dep_rows:
                        if e["src_module"] in keep and e["dst_module"] not in keep:
                            keep.add(e["dst_module"])
                            changed = True
                placeholders = ",".join("?" for _ in keep) if keep else "''"
                nodes_raw = (
                    conn.execute(f"SELECT * FROM modules WHERE module IN ({placeholders}) ORDER BY module", tuple(keep))
                    .fetchall()
                    if keep
                    else []
                )
            else:
                nodes_raw = conn.execute("SELECT * FROM modules ORDER BY package, module").fetchall()
                keep = {r["module"] for r in nodes_raw}

            nodes = []
            for r in nodes_raw:
                nodes.append(
                    {
                        "id": r["module"],
                        "package": r["package"],
                        "audit_status": r["audit_status"],
                        "has_sorry": bool(r["has_sorry"]),
                        "build_ok": r["build_ok"],
                        "line_count": r["line_count"],
                        "build_wall_s": r["build_wall_s"],
                    }
                )
            edges = []
            for e in conn.execute("SELECT src_module, dst_module, edge_kind, cross_package FROM edges WHERE edge_kind='workspace'"):
                if e["src_module"] in keep and e["dst_module"] in keep:
                    edges.append(
                        {
                            "from": e["src_module"],
                            "to": e["dst_module"],
                            "cross_package": bool(e["cross_package"]),
                        }
                    )
            return {"nodes": nodes, "edges": edges}
