#!/usr/bin/env bash
# Run after a full build. Use --check to reject stale entries without writing.
# A refresh can only remove findings. Fix new findings in Lean first.
set -euo pipefail
cd "$(dirname "$0")/.."
driver="$(lake --no-cache --wfail --iofail --quiet query batteries/runLinter)"
test -x "$driver"
exec lake env python3 scripts/check_nolints.py "$driver" "$@"
