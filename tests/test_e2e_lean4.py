"""End-to-end integration tests using REAL Lean 4.36.0 + prebuilt Mathlib + real Goldbach toolkit."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tarfile
import tempfile
import threading
import unittest
import urllib.request
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from goldbach_workbench.auditor import audit_workspace, build_self_contained_audit_slice  # noqa: E402
from goldbach_workbench.catalog import WorkbenchCatalog  # noqa: E402
from goldbach_workbench.compiler import compile_workspace_dag  # noqa: E402
from goldbach_workbench.config import init_workbench  # noqa: E402
from goldbach_workbench.exporter import create_paper_project, export_minimal_bundle  # noqa: E402
from goldbach_workbench.merger import import_package, scan_workspace, sync_vscode_workspace  # noqa: E402
from goldbach_workbench.server import create_server  # noqa: E402

REAL_BASE = Path(os.environ.get("GOLDBACH_E2E_BASE", str(Path.home() / "AI4S" / "workspace" / "goldbach-proofs" / "lean")))
REAL_TOOLCHAIN_BIN = Path(os.environ.get("GOLDBACH_E2E_TOOLCHAIN_BIN", str(Path.home() / "AI4S" / "workspace" / "toolchain" / "bin")))
REAL_TOOLKIT = Path(os.environ.get("GOLDBACH_E2E_TOOLKIT", str(Path.home() / "AI4S" / "workspace" / "goldbach-grh-circle-toolkit")))


@unittest.skipUnless(
    (REAL_BASE / "lean-toolchain").is_file()
    and (REAL_TOOLCHAIN_BIN / "lean").is_file()
    and (REAL_TOOLKIT / "lean" / "GoldbachCircleToolkit" / "GreedyHittingSet.lean").is_file(),
    "Real Lean 4.36.0 + Goldbach Mathlib cache + toolkit not present on this host",
)
class RealLean4EndToEndTests(unittest.TestCase):
    def test_import_real_toolkit_cross_paper_build_cache_audit_export_and_server(self) -> None:
        with tempfile.TemporaryDirectory(prefix="gb-wb-e2e-") as td:
            wb_root = Path(td) / "wb"
            cfg = init_workbench(
                wb_root,
                REAL_BASE,
                toolchain_bin_dir=REAL_TOOLCHAIN_BIN,
                max_parallel=2,
            )
            self.assertEqual(cfg.toolchain, "leanprover/lean4:v4.36.0")
            self.assertTrue(cfg.leanchecker_bin.endswith("leanchecker"))

            # 1. Import a slice of the REAL goldbach-grh-circle-toolkit (GreedyHittingSet + exclude rest for fast test)
            all_kits = [
                f"GoldbachCircleToolkit.{p.stem}"
                for p in (REAL_TOOLKIT / "lean" / "GoldbachCircleToolkit").glob("*.lean")
                if p.stem != "GreedyHittingSet"
            ]
            spec_lib, g1 = import_package(
                cfg,
                str(REAL_TOOLKIT),
                name="circle-toolkit",
                only_roots=["GoldbachCircleToolkit"],
                exclude_modules=all_kits,
            )
            self.assertEqual(g1.package_modules["circle-toolkit"], ["GoldbachCircleToolkit.GreedyHittingSet"])
            self.assertEqual(spec_lib.alignment_status, "inherited")

            # 2. Scaffold a downstream paper that ACTUALLY imports & invokes GoldbachCircleToolkit.greedy_hitting_set
            paper_dir, pkg_name, _ = create_paper_project(
                cfg,
                "demo-paper",
                module_root="DemoPaper",
                imports=["GoldbachCircleToolkit.GreedyHittingSet"],
                description="E2E downstream paper consuming GoldbachCircleToolkit",
            )
            self.assertEqual(pkg_name, "demo-paper")
            main_lean = paper_dir / "lean" / "DemoPaper" / "Main.lean"
            main_lean.write_text(
                "import Mathlib\n"
                "import DemoPaper.Defs\n"
                "import GoldbachCircleToolkit.GreedyHittingSet\n\n"
                "open Finset GoldbachCircleToolkit\n\n"
                "namespace DemoPaper\n\n"
                "/-- Downstream theorem citing GoldbachCircleToolkit.greedy_hitting_set directly. -/\n"
                "theorem downstream_hitting_example :\n"
                "    let U : Finset ℕ := {0, 1, 2, 3}\n"
                "    let F : Finset ℕ := {0, 1, 2}\n"
                "    let S : ℕ → Finset ℕ := fun n => if n = 0 then {0, 1} else if n = 1 then {1, 2} else {2, 3}\n"
                "    ∃ B : Finset ℕ, B ⊆ U ∧ B.card ≤ 2 ∧\n"
                "      ((F.filter (fun n => Disjoint B (S n))).card : ℝ) ≤\n"
                "        (F.card : ℝ) * (1 - (2 : ℝ) / (U.card : ℝ)) ^ 2 := by\n"
                "  intro U F S\n"
                "  have hsub : ∀ n ∈ F, S n ⊆ U := by\n"
                "    intro n hn\n"
                "    simp only [F, mem_insert, mem_singleton] at hn\n"
                "    rcases hn with rfl | rfl | rfl <;> decide\n"
                "  have hsize : ∀ n ∈ F, 2 ≤ (S n).card := by\n"
                "    intro n hn\n"
                "    simp only [F, mem_insert, mem_singleton] at hn\n"
                "    rcases hn with rfl | rfl | rfl <;> decide\n"
                "  exact greedy_hitting_set S hsub (by decide) (by decide) hsize (by decide) 2\n\n"
                "end DemoPaper\n",
                encoding="utf-8",
                newline="\n",
            )

            # Also add a module with `sorry` + conditional dependent to test status propagation
            (paper_dir / "lean" / "DemoPaper" / "OpenLemma.lean").write_text(
                "import Init\nnamespace DemoPaper\ntheorem open_claim : 1 + 1 = 2 := by sorry\nend DemoPaper\n",
                encoding="utf-8",
                newline="\n",
            )
            (paper_dir / "lean" / "DemoPaper" / "CondClaim.lean").write_text(
                "import DemoPaper.OpenLemma\nnamespace DemoPaper\ntheorem uses_open : 1 + 1 = 2 := open_claim\nend DemoPaper\n",
                encoding="utf-8",
                newline="\n",
            )

            graph = scan_workspace(cfg)
            cat = WorkbenchCatalog(cfg.catalog_path)
            cat.sync_from_graph(cfg, graph)

            self.assertEqual(len(graph.cross_package_edges), 1)
            self.assertEqual(
                graph.cross_package_edges[0],
                ("demo-paper", "DemoPaper.Main", "circle-toolkit", "GoldbachCircleToolkit.GreedyHittingSet"),
            )

            # 3. Build full DAG with real Lean 4.36.0
            b1 = compile_workspace_dag(cfg, graph, max_parallel=2, log_fn=lambda m: print("  ", m, flush=True))
            self.assertTrue(b1.ok, msg=f"Build failed: {b1.error_summary} {b1.results}")
            self.assertEqual(b1.compiled_count, 5)
            self.assertEqual(b1.cache_hits, 0)
            cat.record_build(b1)

            # 4. Second build MUST be 100% content-addressed cache hits (0ms hardlinks)
            b2 = compile_workspace_dag(cfg, graph, max_parallel=2)
            self.assertTrue(b2.ok)
            self.assertEqual(b2.compiled_count, 0)
            self.assertEqual(b2.cache_hits, 5)

            # 5. Authoritative Lean Env audit + independent kernels (`leanchecker`, plus `leck` if installed)
            rep_clean = audit_workspace(cfg, graph, target_modules=["DemoPaper.Main"], kernel_engine="leanchecker")
            self.assertTrue(rep_clean.ok, msg=json.dumps(rep_clean.to_dict(), indent=2))
            self.assertEqual(rep_clean.modules["DemoPaper.Main"].status, "PROVED")
            self.assertEqual(rep_clean.modules["DemoPaper.Main"].kernel_verdict, "ACCEPTED")
            self.assertEqual(rep_clean.modules["GoldbachCircleToolkit.GreedyHittingSet"].status, "PROVED")

            if cfg.leck_bin and Path(cfg.leck_bin).is_file():
                rep_leck = audit_workspace(cfg, graph, target_modules=["DemoPaper.Main"], kernel_engine="leck")
                self.assertTrue(rep_leck.ok, msg=json.dumps(rep_leck.to_dict(), indent=2))
                self.assertEqual(rep_leck.modules["DemoPaper.Main"].kernel_verdict, "ACCEPTED")
                # Second leck replay should hit local `.wb/cache/leck` (reused)
                rep_leck2 = audit_workspace(cfg, graph, target_modules=["DemoPaper.Main"], kernel_engine="leck")
                self.assertTrue(rep_leck2.ok, msg=json.dumps(rep_leck2.to_dict(), indent=2))
                self.assertIn("reused", rep_leck2.modules["DemoPaper.Main"].kernel_detail)

            # 6. Audit entire workspace -> verify OPEN_SORRY and CONDITIONAL propagation
            rep_all = audit_workspace(cfg, graph, kernel_engine="none")
            cat.record_audit(rep_all)
            self.assertFalse(rep_all.ok)
            self.assertEqual(rep_all.modules["DemoPaper.OpenLemma"].status, "OPEN_SORRY")
            self.assertEqual(rep_all.modules["DemoPaper.CondClaim"].status, "CONDITIONAL")
            self.assertEqual(rep_all.modules["DemoPaper.Main"].status, "PROVED")

            # 7. Deterministic self-contained audit slice (0 AI)
            sl = build_self_contained_audit_slice(graph, "DemoPaper.Main")
            closure_mods = [m["module"] for m in sl["transitive_workspace_modules"]]
            self.assertEqual(
                closure_mods,
                ["DemoPaper.Defs", "GoldbachCircleToolkit.GreedyHittingSet", "DemoPaper.Main"],
            )

            # 8. Export minimal transitive bundle (.tar.gz) & verify standalone offline `verify_bundle.py`!
            bundle_tar = Path(td) / "demo_paper_bundle.tar.gz"
            exp = export_minimal_bundle(cfg, graph, ["DemoPaper.Main"], bundle_tar, include_oleans=False)
            self.assertTrue(exp["ok"])
            self.assertEqual(exp["module_count"], 3)  # Excludes OpenLemma & CondClaim!

            extract_dir = Path(td) / "extracted"
            with tarfile.open(bundle_tar, "r:gz") as tf:
                tf.extractall(extract_dir)
            bundle_root = extract_dir / "demo_paper_bundle"
            vres = subprocess.run(
                [
                    sys.executable,
                    str(bundle_root / "verify_bundle.py"),
                    "--base",
                    str(REAL_BASE),
                    "--lean",
                    str(REAL_TOOLCHAIN_BIN / "lean"),
                ],
                capture_output=True,
                text=True,
                timeout=300,
            )
            self.assertEqual(vres.returncode, 0, msg=f"Bundle verify failed:\n{vres.stdout}\n{vres.stderr}")
            self.assertIn("BUNDLE VERIFIED SUCCESSFULLY", vres.stdout)

            # 9. Verify local zero-dependency Web server endpoints
            srv = create_server(cfg, host="127.0.0.1", port=0)
            port = srv.server_address[1]
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            try:
                base_url = f"http://127.0.0.1:{port}"
                with urllib.request.urlopen(base_url + "/") as r:
                    html = r.read().decode("utf-8")
                    self.assertIn("Goldbach 本地形式化工作台", html)
                with urllib.request.urlopen(base_url + "/api/overview") as r:
                    ov = json.loads(r.read().decode("utf-8"))
                    self.assertEqual(ov["counts"]["packages"], 2)
                    self.assertEqual(ov["counts"]["cross_package_edges"], 1)
                with urllib.request.urlopen(base_url + "/api/search?q=greedy_hitting_set") as r:
                    sr = json.loads(r.read().decode("utf-8"))
                    self.assertGreaterEqual(len(sr["declarations"]), 1)
                    self.assertEqual(sr["declarations"][0]["full_name"], "GoldbachCircleToolkit.greedy_hitting_set")
                with urllib.request.urlopen(base_url + "/api/graph") as r:
                    gr = json.loads(r.read().decode("utf-8"))
                    self.assertEqual(len(gr["nodes"]), 5)
            finally:
                srv.shutdown()
                srv.server_close()

    def test_audit_hardening_blocks_bypasses_stale_olean_cache_poison_and_tamper(self) -> None:
        """Adversarial regression suite on REAL Lean 4.36.0 + lake + leanchecker (+ fast-lean-kernel/leck)."""
        with tempfile.TemporaryDirectory(prefix="gb-wb-adv-") as td:
            tmp = Path(td)
            wb_root = tmp / "wb"
            cfg = init_workbench(wb_root, REAL_BASE, toolchain_bin_dir=REAL_TOOLCHAIN_BIN, max_parallel=2)

            # 1. Empty workspace lakefile.toml MUST be valid for real `lake env`
            g0 = scan_workspace(cfg)
            ws0 = sync_vscode_workspace(cfg, g0)
            lake_empty = subprocess.run(
                [cfg.lake_bin, "env", "printenv", "LEAN_PATH"],
                cwd=str(ws0),
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(lake_empty.returncode, 0, msg=lake_empty.stderr)

            # 2. Adversarial Lean modules covering every previously exploitable audit bypass
            pkg = tmp / "adv_pkg"
            (pkg / "lean" / "AdvPkg").mkdir(parents=True)
            (pkg / "lean" / "AdvPkg" / "BypassIndent.lean").write_text(
                "import Init\n"
                "  axiom hidden_false : False\n"
                "  theorem indented_goldbach : False := hidden_false\n"
                "theorem π_goldbach : False := hidden_false\n",
                encoding="utf-8",
            )
            (pkg / "lean" / "AdvPkg" / "BypassNamespace.lean").write_text(
                "import Init\n"
                "namespace A.B\n"
                "def innocent : Nat := 1\n"
                "end B\n"
                "private axiom secret_ax : False\n"
                "theorem disguised_false : False := secret_ax\n"
                "end A\n",
                encoding="utf-8",
            )
            (pkg / "lean" / "AdvPkg" / "CleanMod.lean").write_text(
                "import Init\n"
                'def msg : String := "sorry inside string"\n'
                "def qchar : Char := '\"'\n"
                "-- sorry inside comment after quote char\n"
                "def GoldbachProp (n : Nat) : Prop := n = n\n"
                "theorem clean_ok (n : Nat) : GoldbachProp n := rfl\n",
                encoding="utf-8",
            )
            (pkg / "lean" / "AdvPkg" / "AutoImp.lean").write_text(
                "import Init\n"
                "theorem auto_imp_test : x = x := rfl\n",
                encoding="utf-8",
            )

            _, graph = import_package(cfg, str(pkg), name="adv-pkg")
            b1 = compile_workspace_dag(cfg, graph, max_parallel=2)
            self.assertTrue(b1.ok, msg=b1.error_summary)

            # 2a. Indented / Unicode / private-axiom / namespace bypasses MUST ALL fail as AXIOM_VIOLATION
            rep = audit_workspace(
                cfg,
                graph,
                target_modules=["AdvPkg.BypassIndent", "AdvPkg.BypassNamespace", "AdvPkg.CleanMod"],
                kernel_engine="leanchecker",
            )
            self.assertFalse(rep.ok)
            self.assertEqual(rep.modules["AdvPkg.BypassIndent"].status, "AXIOM_VIOLATION")
            self.assertEqual(rep.modules["AdvPkg.BypassNamespace"].status, "AXIOM_VIOLATION")
            # String `"sorry"` + quote char `'"'` must NOT false-positive a clean module!
            self.assertEqual(rep.modules["AdvPkg.CleanMod"].status, "PROVED")
            self.assertEqual(rep.modules["AdvPkg.CleanMod"].kernel_verdict, "ACCEPTED")

            # 2a-ii. Real `fast-lean-kernel` must ACCEPT CleanMod and REJECT BypassIndent
            if cfg.fast_kernel_bin and Path(cfg.fast_kernel_bin).is_file():
                rep_flk_ok = audit_workspace(cfg, graph, target_modules=["AdvPkg.CleanMod"], kernel_engine="fast-lean-kernel")
                self.assertTrue(rep_flk_ok.ok, msg=json.dumps(rep_flk_ok.to_dict(), indent=2))
                self.assertEqual(rep_flk_ok.modules["AdvPkg.CleanMod"].kernel_verdict, "ACCEPTED")

                rep_flk_bad = audit_workspace(cfg, graph, target_modules=["AdvPkg.BypassIndent"], kernel_engine="fast-lean-kernel")
                self.assertFalse(rep_flk_bad.ok)
                self.assertEqual(rep_flk_bad.modules["AdvPkg.BypassIndent"].kernel_verdict, "REJECTED")

            # 2b. `strict_options=True` must NOT be poisoned by cached `strict_options=False` AutoImp.olean
            b_strict = compile_workspace_dag(cfg, graph, target_modules=["AdvPkg.AutoImp"], strict_options=True, force=False)
            self.assertFalse(b_strict.ok)
            self.assertEqual(b_strict.cache_hits, 0)

            # 2c. Export refuses dirty BypassIndent by default; even with allow_sorry=True, verify_bundle.py rejects it!
            with self.assertRaises(ValueError):
                export_minimal_bundle(cfg, graph, ["AdvPkg.BypassIndent"], tmp / "blocked_bundle")
            dirty_bundle = tmp / "dirty_bundle"
            export_minimal_bundle(cfg, graph, ["AdvPkg.BypassIndent"], dirty_bundle, allow_sorry=True)
            vres_dirty = subprocess.run(
                [sys.executable, str(dirty_bundle / "verify_bundle.py"), "--base", str(REAL_BASE), "--lean", str(REAL_TOOLCHAIN_BIN / "lean")],
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(vres_dirty.returncode, 4, msg=vres_dirty.stdout + vres_dirty.stderr)

            # 2d. Export clean module, tamper source after export -> verify_bundle.py MUST reject SHA-256 mismatch (rc=2)
            clean_bundle = tmp / "clean_bundle"
            export_minimal_bundle(cfg, graph, ["AdvPkg.CleanMod"], clean_bundle)
            tampered_src = clean_bundle / "lean" / "AdvPkg" / "CleanMod.lean"
            tampered_src.write_text(tampered_src.read_text(encoding="utf-8") + "\n-- tampered\n", encoding="utf-8")
            vres_tamper = subprocess.run(
                [sys.executable, str(clean_bundle / "verify_bundle.py"), "--base", str(REAL_BASE), "--lean", str(REAL_TOOLCHAIN_BIN / "lean")],
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(vres_tamper.returncode, 2, msg=vres_tamper.stdout + vres_tamper.stderr)

            # 2e. Stale .olean check: tamper CleanMod.lean WITHOUT rebuilding -> audit MUST report STALE!
            (pkg / "lean" / "AdvPkg" / "CleanMod.lean").write_text(
                "import Init\naxiom bad : False\ntheorem clean_ok (n : Nat) : False := bad\n",
                encoding="utf-8",
            )
            g_stale = scan_workspace(cfg)
            rep_stale = audit_workspace(cfg, g_stale, target_modules=["AdvPkg.CleanMod"], kernel_engine="leanchecker")
            self.assertFalse(rep_stale.ok)
            self.assertEqual(rep_stale.modules["AdvPkg.CleanMod"].status, "STALE")

            # 2f. Unknown target module must fail cleanly instead of silent ok=True
            b_typo = compile_workspace_dag(cfg, g_stale, target_modules=["AdvPkg.DoesNotExist"])
            self.assertFalse(b_typo.ok)
            self.assertIn("Unknown target", b_typo.error_summary)


if __name__ == "__main__":
    unittest.main()
