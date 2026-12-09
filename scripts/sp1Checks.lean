import SP1CleanTest.Alignment.Core.StockPreprocessing
import SP1CleanTest.Alignment.Core.BootExecution
import SP1CleanTest.Alignment.Core.LocalCore
import SP1CleanTest.Alignment.Core.SparseBoundaryPayload
import SP1CleanTest.Alignment.Core.StockExecutionChain
import SP1CleanTest.Alignment.Core.StockGlobalMemory

/-! # Compiled whole-assembly regression checks

Each check evaluates complete local assemblies over `ZMod SP1Prime`. As `native_decide` theorems they
ran in Lean's interpreter, which spent 173 of `LocalCore`'s 180 s on them; this driver runs the same
decisions as compiled code. It prints one line per check and exits with status 1 if any fails.
-/

/-- Run every suite, report each check with its time, and fail if any check fails. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--full-elf-key"] then
    let data ← IO.FS.readFile "rust/sp1-comparison/tests/fixtures/public-output/core.json"
    let guest ← IO.ofExcept (Lean.Json.parse data)
    let bytes ← IO.ofExcept (guest.getObjValAs? (Array Nat) "elf")
    let ok := SP1CleanTest.Alignment.Core.StockPreprocessing.checkFullKey ⟨bytes.map UInt8.ofNat⟩
    IO.println s!"{if ok then "PASS" else "FAIL"} StockPreprocessing.full_elf_key"
    return if ok then 0 else 1
  unless args.isEmpty do
    IO.eprintln "usage: sp1Checks [--full-elf-key]"
    return 2
  let suites := [("StockPreprocessing", [("elf_key", SP1CleanTest.Alignment.Core.StockPreprocessing.check)]),
    ("LocalCore", SP1CleanTest.Core.LocalCore.checks),
    ("BootExecution", SP1CleanTest.Core.BootExecution.checks),
    ("BoundaryPayload", [("partition", SP1CleanTest.Alignment.Core.SparseBoundaryPayload.checkPartition)]),
    ("StockExecutionChain", [("guest", SP1CleanTest.Alignment.Core.StockExecutionChain.checkGuest)]),
    ("StockGlobalMemory", [("packed", fun _ => SP1CleanTest.Alignment.Core.StockGlobalMemory.checkGuest true),
      ("split", fun _ => SP1CleanTest.Alignment.Core.StockGlobalMemory.checkGuest false),
      ("hint", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkHint),
      ("elf_inventory", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkElf),
      ("elf_loader", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkElfLoader),
      ("elf_public_output", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkElfPublicOutput),
      ("program_setup", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkProgramSetup),
      ("pages", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkPages),
      ("exceptional_digest", SP1CleanTest.Alignment.Core.StockGlobalMemory.checkExceptional)])]
  let mut failed := 0
  for (suite, checks) in suites do
    for (name, run) in checks do
      let start ← IO.monoMsNow
      let passed := run ()
      let stop ← IO.monoMsNow
      IO.println s!"{if passed then "PASS" else "FAIL"} {suite}.{name} ({stop - start} ms)"
      unless passed do failed := failed + 1
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
