#!/usr/bin/env bash
# Explicit setup: npm ci --prefix tools/backend-gadgets. This checker never installs tools.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ $# != 0 && ( $# != 1 || $1 != --no-build ) ]]; then
  echo 'usage: scripts/check_backend_gadgets.sh [--no-build]' >&2
  exit 2
fi
for prerequisite in node python3 elan git; do
  if ! command -v "$prerequisite" >/dev/null 2>&1; then
    echo "Missing $prerequisite; see tools/backend-gadgets/README.md for explicit setup." >&2
    exit 2
  fi
done
cli=tools/backend-gadgets/node_modules/snarkjs/build/cli.cjs
if [[ ! -f $cli ]]; then
  echo 'Missing pinned snarkjs. Run: npm ci --prefix tools/backend-gadgets' >&2
  exit 2
fi
node <<'JS'
const { engines, dependencies } = require("./tools/backend-gadgets/package.json")
if (process.versions.node !== engines.node) throw Error("Expected Node " + engines.node)
const installed = require("./tools/backend-gadgets/node_modules/snarkjs/package.json")
if (installed.version !== dependencies.snarkjs)
  throw Error("Expected snarkjs " + dependencies.snarkjs + ". Run npm ci --prefix tools/backend-gadgets.")
JS
toolchain=$(cat lean-toolchain)
if ! elan run "$toolchain" lean --version >/dev/null 2>&1; then
  echo "Missing $toolchain. Install it explicitly with: elan toolchain install '$toolchain'" >&2
  exit 2
fi
# These fixtures need the resolved Lean dependencies, but no generated RISC-V model.
PYTHONPATH=scripts python3 - <<'PY'
from check_pins import ROOT, check, checkout_errors

errors = check(ROOT, source_only=True) or checkout_errors(ROOT)
if errors:
    raise SystemExit("\n".join(errors))
PY
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} elan run "$toolchain" lake --no-cache "$@" \
  build --wfail --iofail backendGadgets 2>&1 | python3 scripts/lake_build.py "$@"
scratch=$(mktemp -d .lake/backend-gadgets.XXXXXX)
trap 'rm -rf "$scratch"' EXIT
.lake/build/bin/backendGadgets "$scratch/generated"
python3 - "$scratch/generated" <<'PY'
from pathlib import Path
import sys
generated=Path(sys.argv[1]); committed=Path('export/backend-gadgets')
files=lambda root: {p.relative_to(root) for p in root.rglob('*') if p.is_file()}
if files(generated) != files(committed):
    raise SystemExit('Backend artifact inventory differs; regenerate with .lake/build/bin/backendGadgets export/backend-gadgets')
for path in sorted(files(generated)):
    if (generated/path).read_bytes() != (committed/path).read_bytes():
        raise SystemExit(f'Backend artifact differs: {path}')
print('PASS deterministic backend artifact regeneration')
PY
python3 scripts/check_backend_gadgets.py "$scratch/generated" "$scratch/witnesses" --cli "$cli"
