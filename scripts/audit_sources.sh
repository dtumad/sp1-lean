# Sourced by the Lean source guards after changing to the repository root.
# Include module roots and their submodules. Avoid package caches under .lake.
main_sources=(SP1Clean.lean SP1Clean SP1Lean.lean ToClean.lean ToClean SP1ToMathlib.lean SP1ToMathlib
  scripts/examples/BootRelease.lean
  backends/arklib/BootR1CS.lean backends/arklib/BootTables.lean backends/arklib/BootTables
  backends/arklib/CleanArkLib.lean backends/arklib/CleanArkLib)
proof_sources=("${main_sources[@]}" SP1LeanTest.lean SP1CleanTest
  backends/arklib/CleanArkLibTest.lean backends/arklib/CleanArkLibTest)

# Grep returns 1 for an empty result. Missing inputs and read errors must fail the audit.
no_lean_matches() {
  local status=0
  grep -rnE --include='*.lean' "$@" || status=$?
  [[ "$status" == 1 ]]
}
