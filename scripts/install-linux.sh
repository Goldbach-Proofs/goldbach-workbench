#!/usr/bin/env bash
# Goldbach Local Formalization Workbench — Linux B-end Setup & Preflight Script
# Zero root, zero Docker, zero pip/npm external dependencies (Python 3.10+ stdlib only).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
LAUNCHER="$REPO_ROOT/bin/gb-workbench"

WB_DIR=""
BASE_DIR=""
TOOLCHAIN_BIN=""
INSTALL_BIN=1

usage() {
  cat <<'EOF'
Usage: bash scripts/install-linux.sh --base <path/to/ci-lean-base> [options]

Options:
  --base <dir>           CI-aligned Lean project directory containing lean-toolchain & .lake (required)
  --dir <dir>            Workbench directory to initialize (default: ./gb-workbench-home)
  --toolchain-bin <dir>  Directory containing lean/lake binaries (auto-detected if omitted)
  --no-symlink           Do not create ~/.local/bin/gb-workbench symlink
  -h, --help             Show this help
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --base)
      [[ $# -ge 2 ]] || { echo "ERROR: --base requires a directory argument" >&2; usage; exit 2; }
      BASE_DIR="$2"; shift 2 ;;
    --dir)
      [[ $# -ge 2 ]] || { echo "ERROR: --dir requires a directory argument" >&2; usage; exit 2; }
      WB_DIR="$2"; shift 2 ;;
    --toolchain-bin)
      [[ $# -ge 2 ]] || { echo "ERROR: --toolchain-bin requires a directory argument" >&2; usage; exit 2; }
      TOOLCHAIN_BIN="$2"; shift 2 ;;
    --no-symlink) INSTALL_BIN=0; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage; exit 2 ;;
  esac
done

if [[ "$(uname -s)" != "Linux" ]]; then
  echo "ERROR: This installer targets Linux (x86_64/arm64, including WSL2 Linux)." >&2
  exit 1
fi

if ! command -v python3 >/dev/null 2>&1; then
  echo "ERROR: python3 is required (>= 3.10)." >&2
  exit 1
fi

python3 -c 'import sys; assert sys.version_info >= (3, 10), f"Python 3.10+ required, got {sys.version}"'

chmod +x "$LAUNCHER"

if [[ "$INSTALL_BIN" -eq 1 ]]; then
  mkdir -p "$HOME/.local/bin"
  ln -sf "$LAUNCHER" "$HOME/.local/bin/gb-workbench"
  echo "[OK] Linked ~/.local/bin/gb-workbench -> $LAUNCHER"
fi

if [[ -z "$BASE_DIR" ]]; then
  echo "[INFO] --base not provided; CLI installed. Initialize a workbench anytime with:"
  echo "  $LAUNCHER init --dir ./my-workbench --base /path/to/goldbach-proofs/lean"
  exit 0
fi

WB_DIR="${WB_DIR:-$PWD/gb-workbench-home}"
INIT_ARGS=(init --dir "$WB_DIR" --base "$BASE_DIR")
if [[ -n "$TOOLCHAIN_BIN" ]]; then
  INIT_ARGS+=(--toolchain-bin "$TOOLCHAIN_BIN")
fi

"$LAUNCHER" "${INIT_ARGS[@]}"
echo ""
"$LAUNCHER" doctor --dir "$WB_DIR"
echo ""
echo "Ready! Common next steps:"
echo "  1. Import a math library : $LAUNCHER import /path/to/your-math-repo --dir $WB_DIR"
echo "  2. Build DAG (cached)    : $LAUNCHER build --dir $WB_DIR"
echo "  3. Axiom + kernel audit  : $LAUNCHER audit --dir $WB_DIR"
echo "  4. Start Local Web UI    : $LAUNCHER serve --dir $WB_DIR --port 8765"
echo "  5. Open in VS Code       : code $WB_DIR/workspace"
