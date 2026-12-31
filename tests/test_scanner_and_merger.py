"""Unit tests for Lean 4 scanner, CI alignment, collision/cycle detection, and SQLite catalog."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

SRC = Path(__file__).resolve().parents[1] / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from goldbach_workbench.auditor import _run_leck_verify_batch, build_self_contained_audit_slice  # noqa: E402
from goldbach_workbench.catalog import WorkbenchCatalog  # noqa: E402
from goldbach_workbench.config import PackageSpec, WorkbenchConfig  # noqa: E402
from goldbach_workbench.exporter import create_paper_project, export_minimal_bundle  # noqa: E402
from goldbach_workbench.merger import (  # noqa: E402
    compute_module_cache_key,
    import_package,
    remove_package,
    scan_workspace,
    sync_vscode_workspace,
)
from goldbach_workbench.scanner import (  # noqa: E402
    discover_package_layout,
    scan_lean_module,
    strip_lean_comments_and_extract_docstrings,
)


def _make_fake_base(tmp: Path) -> tuple[Path, Path]:
    base_lean = tmp / "base" / "lean"
    (base_lean / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
    (base_lean / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean").write_bytes(b"ok")
    (base_lean / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (base_lean / "lake-manifest.json").write_text(
        json.dumps({"packages": [{"name": "mathlib", "rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"}]}),
        encoding="utf-8",
    )
    fake_lean = tmp / "fake_lean"
    fake_lean.write_text("#!/bin/sh\necho 'Lean 4.36.0'\n", encoding="utf-8")
    fake_lean.chmod(0o755)
    return base_lean, fake_lean


def _make_cfg(wb_root: Path, base_lean: Path, fake_lean: Path) -> WorkbenchConfig:
    cfg = WorkbenchConfig(
        workbench_root=wb_root,
        base_lean_dir=base_lean,
        lean_bin=str(fake_lean),
        lake_bin=str(fake_lean),
        toolchain="leanprover/lean4:v4.36.0",
        mathlib_rev="fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
        base_snapshot_id="test-snap-001",
    )
    cfg.save()
    return cfg


class ScannerAndMergerTests(unittest.TestCase):
    def test_strip_nested_comments_and_docstrings(self) -> None:
        src = (
            "/- outer /- nested sorry -/ still comment -/\n"
            "-- line comment sorry native_decide\n"
            "/-- Doc for foo -/\n"
            "theorem foo (n : ℕ) : n = n := rfl\n"
        )
        cleaned, docs = strip_lean_comments_and_extract_docstrings(src)
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("native_decide", cleaned)
        self.assertEqual(docs.get(3), "Doc for foo")
        self.assertEqual(len(cleaned.splitlines()), len(src.splitlines()))

    def test_scan_declarations_namespaces_and_flags(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Demo" / "ModA.lean"
            f.parent.mkdir(parents=True)
            f.write_text(
                "import Mathlib\n"
                "import Demo.Helper\n\n"
                "namespace Demo.Sub\n\n"
                "/-- Main theorem doc -/\n"
                "theorem sub_bound (a b : ℕ) : a - b ≤ a := by\n"
                "  sorry\n\n"
                "private lemma helper_priv : True := trivial\n\n"
                "end Demo.Sub\n",
                encoding="utf-8",
            )
            sm = scan_lean_module("Demo.ModA", "demo", f, root)
            self.assertEqual(sm.imports, ["Mathlib", "Demo.Helper"])
            self.assertTrue(sm.has_sorry)
            self.assertEqual(len(sm.declarations), 2)
            d0 = sm.declarations[0]
            self.assertEqual(d0.full_name, "Demo.Sub.sub_bound")
            self.assertEqual(d0.docstring, "Main theorem doc")
            self.assertTrue(d0.has_sorry)
            self.assertTrue(d0.nat_sub_risk)
            self.assertEqual(sm.declarations[1].visibility, "private")
            self.assertIn("has_sorry", {fl.code for fl in sm.static_flags})

    def test_module_header_imports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Demo.lean"
            f.write_text(
                "/- copyright -/\nmodule\n\nprelude\n"
                "public import Init\n"
                "public meta import Lean.Parser\n"
                "import all Init\n"
                "meta import /- split across lines -/\n  Lean.Elab\n"
                "import Std -- last header import\n"
                "namespace Demo\n"
                "import NotInHeader\n",
                encoding="utf-8",
            )
            sm = scan_lean_module("Demo", "demo", f, root)
            self.assertEqual(sm.imports, ["Init", "Lean.Parser", "Lean.Elab", "Std"])

            f.write_text("prelude\nimport Init\n", encoding="utf-8")
            self.assertEqual(scan_lean_module("Demo", "demo", f, root).imports, ["Init"])

    def test_quoted_import_segments_and_command_boundary(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Demo.lean"
            f.write_text(
                "module\npublic import«Init»import Init.«Prelude»\n"
                "import all Init\nimport Std#check Nat\n",
                encoding="utf-8",
            )
            sm = scan_lean_module("Demo", "demo", f, root)
            self.assertEqual(sm.imports, ["Init", "Init.Prelude", "Std"])

            # Unsupported names must not turn into paths, partial imports or a lost tail.
            f.write_text(
                "import «../Other»\nimport Demo.«A.B»\nimport Demo.Core'\n"
                "import «not -- a comment»\nimport «not /- a comment»\nimport Std\n",
                encoding="utf-8",
            )
            self.assertEqual(scan_lean_module("Demo", "demo", f, root).imports, ["Std"])

    def test_module_imports_invalidate_downstream_cache(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            cfg = _make_cfg(tmp / "wb", *_make_fake_base(tmp))
            for name in ("lib", "app"):
                root = tmp / name
                root.mkdir()
                cfg.packages.append(PackageSpec(name, "library", str(root), str(root), str(root)))
            lib = tmp / "lib" / "Library.lean"
            lib.write_text("module\npublic def value : Nat := 1\n", encoding="utf-8")
            (tmp / "app" / "Client.lean").write_text(
                "module\npublic import Library\nimport all Library\n", encoding="utf-8"
            )

            before = scan_workspace(cfg)
            self.assertEqual(before.cross_package_edges, [("app", "Client", "lib", "Library")])
            self.assertEqual(before.transitive_closure(["Client"]), ["Library", "Client"])

            lib.write_text("module\npublic def value : Nat := 2\n", encoding="utf-8")
            after = scan_workspace(cfg)
            self.assertNotEqual(before.cache_keys["Client"], after.cache_keys["Client"])
            self.assertNotEqual(before.source_fingerprints["Client"], after.source_fingerprints["Client"])

    def test_alignment_collision_and_cycle_guards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            base_lean, fake_lean = _make_fake_base(tmp)
            cfg = _make_cfg(tmp / "wb", base_lean, fake_lean)

            # Package A (aligned pure lean/ dir)
            pkg_a = tmp / "pkg_a"
            (pkg_a / "lean" / "LibA").mkdir(parents=True)
            (pkg_a / "lean" / "LibA" / "Core.lean").write_text(
                "import Mathlib\nnamespace LibA\ntheorem thmA : True := trivial\nend LibA\n",
                encoding="utf-8",
            )
            spec_a, g1 = import_package(cfg, str(pkg_a), name="pkg-a")
            self.assertEqual(spec_a.alignment_status, "inherited")
            self.assertIn("LibA.Core", g1.modules)

            # Package B with mismatched toolchain -> rejected unless allow_mismatch
            pkg_b = tmp / "pkg_b"
            (pkg_b / "lean" / "LibB").mkdir(parents=True)
            (pkg_b / "lean-toolchain").write_text("leanprover/lean4:v4.20.0\n", encoding="utf-8")
            (pkg_b / "lean" / "LibB" / "UseA.lean").write_text(
                "import LibA.Core\nnamespace LibB\ntheorem thmB : True := LibA.thmA\nend LibB\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                import_package(cfg, str(pkg_b), name="pkg-b")

            # Fix toolchain -> succeeds and creates cross-package edge
            (pkg_b / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            spec_b, g2 = import_package(cfg, str(pkg_b), name="pkg-b")
            self.assertEqual(spec_b.alignment_status, "inherited")
            self.assertEqual(g2.topo_order, ["LibA.Core", "LibB.UseA"])
            self.assertEqual(len(g2.cross_package_edges), 1)
            self.assertEqual(g2.cross_package_edges[0], ("pkg-b", "LibB.UseA", "pkg-a", "LibA.Core"))

            # Collision test: Package C tries to define LibA.Core
            pkg_c = tmp / "pkg_c"
            (pkg_c / "lean" / "LibA").mkdir(parents=True)
            (pkg_c / "lean" / "LibA" / "Core.lean").write_text("theorem dup : True := trivial\n", encoding="utf-8")
            with self.assertRaises(ValueError) as cm:
                import_package(cfg, str(pkg_c), name="pkg-c")
            self.assertIn("collision", str(cm.exception).lower())

            # Cycle test: Package D introduces cycle LibD.X -> LibD.Y -> LibD.X
            pkg_d = tmp / "pkg_d"
            (pkg_d / "lean" / "LibD").mkdir(parents=True)
            (pkg_d / "lean" / "LibD" / "X.lean").write_text("import LibD.Y\n", encoding="utf-8")
            (pkg_d / "lean" / "LibD" / "Y.lean").write_text("import LibD.X\n", encoding="utf-8")
            with self.assertRaises(ValueError) as cm2:
                import_package(cfg, str(pkg_d), name="pkg-d")
            self.assertIn("cycle", str(cm2.exception).lower())
            # Rolled back cleanly
            self.assertIsNone(cfg.get_package("pkg-d"))

            # Catalog sync + search
            cat = WorkbenchCatalog(cfg.catalog_path)
            cat.sync_from_graph(cfg, g2)
            hits = cat.search_declarations("thmB")
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0]["full_name"], "LibB.thmB")

            # Remove package
            g3 = remove_package(cfg, "pkg-b")
            self.assertNotIn("LibB.UseA", g3.modules)

    def test_cache_key_transitive_sensitivity(self) -> None:
        k1 = compute_module_cache_key(
            base_snapshot_id="s1", toolchain="4.36.0", module="A", source_sha256="aaa", direct_dep_keys=[]
        )
        k2 = compute_module_cache_key(
            base_snapshot_id="s1", toolchain="4.36.0", module="B", source_sha256="bbb", direct_dep_keys=[k1]
        )
        k1_mod = compute_module_cache_key(
            base_snapshot_id="s1", toolchain="4.36.0", module="A", source_sha256="aaa2", direct_dep_keys=[]
        )
        k2_mod = compute_module_cache_key(
            base_snapshot_id="s1", toolchain="4.36.0", module="B", source_sha256="bbb", direct_dep_keys=[k1_mod]
        )
        k1_strict = compute_module_cache_key(
            base_snapshot_id="s1",
            toolchain="4.36.0",
            module="A",
            source_sha256="aaa",
            direct_dep_keys=[],
            strict_options=True,
        )
        self.assertNotEqual(k2, k2_mod)
        self.assertNotEqual(k1, k1_strict)

    def test_scanner_lexer_namespace_unicode_and_full_body(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Demo" / "Edge.lean"
            f.parent.mkdir(parents=True)
            f.write_text(
                'import Init\n'
                'def msg : String := "sorry not a sorry"\n'
                "def qchar : Char := '\"'\n"
                '-- comment after quote char with sorry\n'
                'def VacuousProp (n : Nat) : Prop := True\n'
                'structure FakeCert where\n'
                '  trivial_field : Unit\n'
                'namespace A.B\n'
                'def inside_ab : Nat := 1\n'
                'end B\n'
                'theorem under_a : True := trivial\n'
                '  theorem indented_thm : True := trivial\n'
                'theorem π_thm : True := trivial\n'
                'end A\n',
                encoding="utf-8",
            )
            sm = scan_lean_module("Demo.Edge", "demo", f, root)
            self.assertFalse(sm.has_sorry)
            by_name = {d.full_name: d for d in sm.declarations}
            self.assertIn("A.B.inside_ab", by_name)
            self.assertIn("A.under_a", by_name)
            self.assertIn("A.indented_thm", by_name)
            self.assertIn("A.π_thm", by_name)
            self.assertIn(":= True", by_name["VacuousProp"].body)
            self.assertIn("trivial_field : Unit", by_name["FakeCert"].body)

    def test_security_and_workspace_preservation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            base_lean, fake_lean = _make_fake_base(tmp)
            cfg = _make_cfg(tmp / "wb", base_lean, fake_lean)

            # 1. Path traversal in create_paper_project must fail BEFORE touching filesystem
            with self.assertRaises(ValueError):
                create_paper_project(cfg, "../escaped", module_root="Escaped")
            self.assertFalse((tmp / "wb" / "escaped").exists())

            # 2. Empty workspace lakefile.toml must use top-level [leanOptions] (never orphan [lean_lib.leanOptions])
            g0 = scan_workspace(cfg)
            ws = sync_vscode_workspace(cfg, g0)
            toml_text = (ws / "lakefile.toml").read_text(encoding="utf-8")
            self.assertIn("[leanOptions]", toml_text)
            self.assertNotIn("[lean_lib.leanOptions]", toml_text)

            # 3. User-created regular file under workspace/src must survive sync_vscode_workspace
            paper_dir, _, g1 = create_paper_project(cfg, "my-paper", module_root="MyPaper")
            user_file = cfg.workspace_dir / "src" / "MyPaper" / "UserDraft.lean"
            user_file.write_text("theorem keep_me : True := trivial\n", encoding="utf-8")
            sync_vscode_workspace(cfg, g1)
            self.assertTrue(user_file.is_file())

            # 4. Export must refuse to overwrite an existing directory unless overwrite=True
            victim = tmp / "existing_dir"
            victim.mkdir()
            (victim / "important.txt").write_text("do not delete", encoding="utf-8")
            with self.assertRaises(FileExistsError):
                export_minimal_bundle(cfg, g1, ["MyPaper.Main"], victim)
            self.assertTrue((victim / "important.txt").is_file())

            # 5. Audit slice exposes full definition body
            sl = build_self_contained_audit_slice(g1, "MyPaper.Main")
            defs = sl["custom_non_mathlib_definitions"]
            self.assertTrue(any("0 ≤ n" in d.get("body", "") for d in defs))

    def test_leck_verify_batch_protocol_and_oom_backoff(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            base_lean, fake_lean = _make_fake_base(tmp)
            cfg = _make_cfg(tmp / "wb", base_lean, fake_lean)

            pkg = tmp / "pkg_l"
            (pkg / "lean" / "ModL").mkdir(parents=True)
            (pkg / "lean" / "ModL" / "A.lean").write_text("import Init\ntheorem a : True := trivial\n", encoding="utf-8")
            (pkg / "lean" / "ModL" / "B.lean").write_text("import ModL.A\ntheorem b : True := a\n", encoding="utf-8")
            _, g = import_package(cfg, str(pkg), name="pkg-l")

            # Materialize fake .oleans for ModL.A and ModL.B
            for mod in ("ModL.A", "ModL.B"):
                op = cfg.olean_dir / Path(*mod.split(".")).with_suffix(".olean")
                op.parent.mkdir(parents=True, exist_ok=True)
                op.write_bytes(b"fake-olean-" + mod.encode())

            # Mock `leck` that simulates OOM on -j2, succeeds with verified JSON on -j1
            marker = tmp / "leck_calls.log"
            mock_leck = tmp / "leck"
            mock_leck.write_text(
                "#!/usr/bin/env python3\n"
                "import json, os, sys\n"
                f"with open({str(marker)!r}, 'a') as f:\n"
                "    f.write(' '.join(sys.argv[1:]) + '\\n')\n"
                "assert sys.argv[1] == 'verify'\n"
                "prep_path = sys.argv[sys.argv.index('--prepared') + 1]\n"
                "prep = json.loads(open(prep_path).read())\n"
                "assert 'targets' in prep and 'modules' in prep\n"
                "if '-j2' in sys.argv:\n"
                "    sys.stderr.write('std::bad_alloc\\n')\n"
                "    sys.exit(1)\n"
                "mods = [{'name': t, 'state': 'replayed', 'duration_ms': 12} for t in prep['targets']]\n"
                "print(json.dumps({'outcome': 'verified', 'modules': mods}))\n",
                encoding="utf-8",
            )
            mock_leck.chmod(0o755)
            cfg.leck_bin = str(mock_leck)

            logs: list[str] = []
            out = _run_leck_verify_batch(
                cfg,
                g,
                ["ModL.A", "ModL.B"],
                [base_lean / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"],
                str(cfg.olean_dir),
                logs.append,
            )
            self.assertEqual(out["ModL.A"][0], "ACCEPTED")
            self.assertEqual(out["ModL.B"][0], "ACCEPTED")
            self.assertTrue(any("stepping down" in ln for ln in logs))
            calls = marker.read_text(encoding="utf-8").splitlines()
            self.assertGreaterEqual(len(calls), 2)

    def test_lakefile_lib_discovery_skips_exe(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "repo"
            (repo / "lean" / "MyLib").mkdir(parents=True)
            (repo / "lean" / "lakefile.toml").write_text(
                'name = "demo"\n[[lean_lib]]\nname = "MyLib"\n[[lean_exe]]\nname = "cli"\nroot = "CliMain"\n',
                encoding="utf-8",
            )
            (repo / "lean" / "MyLib" / "Basic.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            (repo / "lean" / "CliMain.lean").write_text("def main : IO Unit := pure ()\n", encoding="utf-8")
            layout = discover_package_layout(repo)
            self.assertEqual(list(layout.modules.keys()), ["MyLib.Basic"])


if __name__ == "__main__":
    unittest.main()
