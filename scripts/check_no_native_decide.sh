#!/usr/bin/env bash
# Gate: compiler certificates belong in the test library.
#
# The compiled audit rejects compiler certificates in production. This early source check
# also catches uses in anonymous examples before a build. Named Sail platform operations
# have a separate, explicit policy. Keep executable checks in SP1CleanTest.
#
# Scope includes the native libraries and both boot clients and the CleanArkLib backend sources.
# `SP1CleanTest/` is the sanctioned home, while `docs/` and `scripts/` legitimately mention these
# tactics. There are zero legitimate main-library uses, so any case-insensitive hit fails the gate.
#
# Used by `scripts/run_audit.sh` (A2 gate) and `.github/workflows/lean_action_ci.yml`
# (the lightweight `guards` job). Exit 0 = clean, 1 = reintroduced.
#
# Usage: scripts/check_no_native_decide.sh   (from the repo root)

set -uo pipefail
cd "$(dirname "$0")/.."

source scripts/audit_sources.sh || exit 1
if ! no_lean_matches -i 'native_decide|bv_decide' "${main_sources[@]}"; then
  echo "FAIL: native_decide or bv_decide found in a production Lean source." >&2
  echo "Use a kernel proof or move the executable check to SP1CleanTest." >&2
  exit 1
fi
exit 0
