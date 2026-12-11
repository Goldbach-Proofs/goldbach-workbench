"""Fast HTTP API integration tests for the zero-dependency local Web Workbench server."""
from __future__ import annotations

import json
import sys
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from goldbach_workbench.catalog import WorkbenchCatalog  # noqa: E402
from goldbach_workbench.config import WorkbenchConfig  # noqa: E402
from goldbach_workbench.merger import scan_workspace, sync_vscode_workspace  # noqa: E402
from goldbach_workbench.server import create_server  # noqa: E402


def _http_json(
    url: str,
    payload: dict | None = None,
    *,
    token: str | None = None,
    content_type: str = "application/json",
    origin: str | None = None,
) -> tuple[int, dict]:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    headers: dict[str, str] = {}
    if payload is not None:
        headers["Content-Type"] = content_type
    if token is not None:
        headers["X-Workbench-Token"] = token
    if origin is not None:
        headers["Origin"] = origin
    req = urllib.request.Request(url, data=data, headers=headers, method="POST" if payload is not None else "GET")
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        return exc.code, json.loads(exc.read().decode("utf-8"))


class ServerApiTests(unittest.TestCase):
    def test_full_rest_workflow_without_lean_execution(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            base_lean = tmp / "base" / "lean"
            (base_lean / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            (base_lean / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean").write_bytes(b"ok")
            (base_lean / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (base_lean / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"name": "mathlib", "rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"}]}),
                encoding="utf-8",
            )
            fake_lean = tmp / "lean"
            fake_lean.write_text("#!/bin/sh\necho 'Lean 4.36.0'\n", encoding="utf-8")
            fake_lean.chmod(0o755)

            cfg = WorkbenchConfig(
                workbench_root=tmp / "wb",
                base_lean_dir=base_lean,
                lean_bin=str(fake_lean),
                lake_bin=str(fake_lean),
                toolchain="leanprover/lean4:v4.36.0",
                mathlib_rev="fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
                base_snapshot_id="snap-api-test",
            )
            cfg.save()
            g = scan_workspace(cfg)
            sync_vscode_workspace(cfg, g)
            WorkbenchCatalog(cfg.catalog_path).sync_from_graph(cfg, g)

            # Prepare an external library to import over HTTP
            ext_lib = tmp / "ext_lib"
            (ext_lib / "lean" / "ExtKit").mkdir(parents=True)
            (ext_lib / "lean" / "ExtKit" / "Core.lean").write_text(
                "import Mathlib\nnamespace ExtKit\ndef myWeight (n : ℕ) : ℕ := n + 1\ntheorem weight_pos (n : ℕ) : 0 < myWeight n := by omega\nend ExtKit\n",
                encoding="utf-8",
            )

            srv = create_server(cfg, host="127.0.0.1", port=0)
            port = srv.server_address[1]
            tok = srv.auth_token
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            base_url = f"http://127.0.0.1:{port}"
            try:
                st, body = _http_json(base_url + "/health")
                self.assertEqual(st, 200)
                self.assertEqual(body["status"], "ok")

                # Verify HTML embeds per-session token meta tag
                with urllib.request.urlopen(base_url + "/", timeout=10) as r:
                    html = r.read().decode("utf-8")
                    self.assertIn(f'content="{tok}"', html)

                # CSRF / Auth guards: missing token, bad origin, text/plain Content-Type MUST be rejected
                st, _ = _http_json(base_url + "/api/sync", {})
                self.assertEqual(st, 403)
                st, _ = _http_json(base_url + "/api/sync", {}, token=tok, content_type="text/plain")
                self.assertEqual(st, 415)
                st, _ = _http_json(base_url + "/api/sync", {}, token=tok, origin="https://evil.attacker.com")
                self.assertEqual(st, 403)

                # Import library via authenticated POST /api/import
                st, body = _http_json(base_url + "/api/import", {"source": str(ext_lib), "name": "ext-kit"}, token=tok)
                self.assertEqual(st, 200, msg=body)
                self.assertEqual(body["module_count"], 1)

                # Create paper depending on ExtKit.Core via POST /api/new-paper
                st, body = _http_json(
                    base_url + "/api/new-paper",
                    {"name": "p1", "module_root": "PaperOne", "imports": ["ExtKit.Core"], "description": "API paper"},
                    token=tok,
                )
                self.assertEqual(st, 200, msg=body)
                self.assertEqual(body["paper"], "p1")

                # Overview shows 2 packages + 1 cross-package edge
                st, ov = _http_json(base_url + "/api/overview")
                self.assertEqual(st, 200)
                self.assertEqual(ov["counts"]["packages"], 2)
                self.assertEqual(ov["counts"]["cross_package_edges"], 1)
                self.assertIn("available_kernels", ov["meta"])

                # Search declarations
                st, sr = _http_json(base_url + "/api/search?q=weight_pos")
                self.assertEqual(st, 200)
                self.assertEqual(sr["declarations"][0]["full_name"], "ExtKit.weight_pos")

                # Slice shows custom non-Mathlib definitions WITH full RHS body (`:= n + 1`)
                st, sl = _http_json(base_url + "/api/slice?module=PaperOne.Main")
                self.assertEqual(st, 200)
                defs_by_name = {d["full_name"]: d for d in sl["custom_non_mathlib_definitions"]}
                self.assertIn("ExtKit.myWeight", defs_by_name)
                self.assertIn(":= n + 1", defs_by_name["ExtKit.myWeight"]["body"])
                self.assertIn("PaperOne.PaperSampleBound", defs_by_name)

                # Blind read-back is disabled by default (0-AI guarantee)
                st, rb = _http_json(
                    base_url + "/api/readback",
                    {"module": "ExtKit.Core", "decl": "ExtKit.weight_pos"},
                    token=tok,
                )
                self.assertEqual(st, 200)
                self.assertFalse(rb["ok"])
                self.assertIn("disabled by default", rb["error"])

                # HTTP /api/export MUST refuse to delete/overwrite an existing directory
                victim_dir = tmp / "victim_dir"
                victim_dir.mkdir()
                (victim_dir / "thesis.tex").write_text("precious", encoding="utf-8")
                st, ex_fail = _http_json(
                    base_url + "/api/export",
                    {"modules": ["PaperOne.Main"], "out": str(victim_dir)},
                    token=tok,
                )
                self.assertEqual(st, 400)
                self.assertTrue((victim_dir / "thesis.tex").is_file())

                # Export minimal bundle (.tar.gz)
                out_tar = tmp / "p1_export.tar.gz"
                st, ex = _http_json(
                    base_url + "/api/export",
                    {"modules": ["PaperOne.Main"], "out": str(out_tar)},
                    token=tok,
                )
                self.assertEqual(st, 200, msg=ex)
                self.assertEqual(ex["module_count"], 3)
                self.assertTrue(out_tar.is_file())

                # Remove package
                st, rm = _http_json(base_url + "/api/remove", {"name": "p1"}, token=tok)
                self.assertEqual(st, 200)
                self.assertEqual(rm["remaining_modules"], 1)
            finally:
                srv.shutdown()
                srv.server_close()


if __name__ == "__main__":
    unittest.main()
