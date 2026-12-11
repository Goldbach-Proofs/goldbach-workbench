#!/usr/bin/env bash
# End-to-end smoke demo: init workbench -> import goldbach-grh-circle-toolkit -> create downstream paper
# -> build with content cache -> audit axioms & leanchecker -> export minimal bundle -> verify offline.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
CLI="$REPO_ROOT/bin/gb-workbench"

BASE_DIR="${1:-${GOLDBACH_BASE_DIR:-$HOME/AI4S/workspace/goldbach-proofs/lean}}"
TOOLKIT_DIR="${2:-${GOLDBACH_TOOLKIT_DIR:-$HOME/AI4S/workspace/goldbach-grh-circle-toolkit}}"
TOOLCHAIN_BIN="${3:-${GOLDBACH_TOOLCHAIN_BIN:-$HOME/AI4S/workspace/toolchain/bin}}"
WORK_TMP="$(mktemp -d -t gb-workbench-demo-XXXXXX)"
trap 'rm -rf "$WORK_TMP"' EXIT

echo "=== 1. Init Workbench ==="
"$CLI" init --dir "$WORK_TMP/wb" --base "$BASE_DIR" --toolchain-bin "$TOOLCHAIN_BIN"
"$CLI" doctor --dir "$WORK_TMP/wb"

echo "=== 2. Import GoldbachCircleToolkit (GreedyHittingSet slice) ==="
"$CLI" import "$TOOLKIT_DIR" --dir "$WORK_TMP/wb" --name circle-toolkit --only-root GoldbachCircleToolkit \
  --exclude-module GoldbachCircleToolkit.FareySobolevKit \
  --exclude-module GoldbachCircleToolkit.AnalyticTricksKit \
  --exclude-module GoldbachCircleToolkit.VinogradovReciprocalKit \
  --exclude-module GoldbachCircleToolkit.FejerSamplingKit \
  --exclude-module GoldbachCircleToolkit.PlancherelMellinPrimeKit \
  --exclude-module GoldbachCircleToolkit.ArithProgCircleKit \
  --exclude-module GoldbachCircleToolkit.PolynomialMomentBarrierKit \
  --exclude-module GoldbachCircleToolkit.FiberGaussCircleKit \
  --exclude-module GoldbachCircleToolkit.PrescribedResiduePacketsAC \
  --exclude-module GoldbachCircleToolkit.LinnikZeroDiagMajorantKit \
  --exclude-module GoldbachCircleToolkit.QuadraticStructuralDecompKit \
  --exclude-module GoldbachCircleToolkit.CongruenceVarianceCircleKit \
  --exclude-module GoldbachCircleToolkit.PolynomialEnergyKit \
  --exclude-module GoldbachCircleToolkit.WeylDifferencingHuaKit

echo "=== 3. Scaffold Downstream Paper ==="
"$CLI" new-paper demo-paper --dir "$WORK_TMP/wb" --root DemoPaper \
  --import GoldbachCircleToolkit.GreedyHittingSet \
  --desc "Smoke test paper importing GoldbachCircleToolkit"

echo "=== 4. Build DAG (Cold + Warm Cache Check) ==="
"$CLI" build --dir "$WORK_TMP/wb"
"$CLI" build --dir "$WORK_TMP/wb"

echo "=== 5. Authoritative Axiom & Kernel Audit ==="
"$CLI" audit --dir "$WORK_TMP/wb" --kernel leanchecker

echo "=== 6. Search Catalog (0-AI) ==="
"$CLI" search "greedy_hitting_set" --dir "$WORK_TMP/wb"

echo "=== 7. Export Minimal Bundle & Verify Standalone ==="
"$CLI" export DemoPaper.Main --dir "$WORK_TMP/wb" --out "$WORK_TMP/demo-bundle.tar.gz"
mkdir -p "$WORK_TMP/unpacked"
tar -xzf "$WORK_TMP/demo-bundle.tar.gz" -C "$WORK_TMP/unpacked"
python3 "$WORK_TMP/unpacked/demo-bundle/verify_bundle.py" --base "$BASE_DIR" --lean "$TOOLCHAIN_BIN/lean"

echo "=== SMOKE DEMO PASSED ==="
