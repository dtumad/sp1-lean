module

import SP1CleanTest.Integration.StockPreprocessing
import SP1CleanTest.Alignment.Core.BootExecution
import SP1CleanTest.Alignment.Core.BootElf
import SP1CleanTest.Alignment.Core.LocalCore
import SP1CleanTest.Alignment.Core.SparseBoundaryPayload
import SP1CleanTest.Integration.StockExecutionChain
import SP1CleanTest.Integration.StockGlobalMemory

/-! # Compiled whole-assembly regression checks

Each check evaluates complete local assemblies over `ZMod SP1Prime`. As `native_decide` theorems they
ran in Lean's interpreter, which spent 173 of `LocalCore`'s 180 s on them; this driver runs the same
decisions as compiled code. It prints one line per check and exits with status 1 if any fails.
-/

private def inventory : List (String × List (String × (Unit → Bool))) :=
  [("StockPreprocessing", [("elf_key", SP1CleanTest.Integration.StockPreprocessing.check)]),
    ("LocalCore", SP1CleanTest.Core.LocalCore.checks),
    ("BootExecution", SP1CleanTest.Core.BootExecution.checks),
    ("BootElf", SP1CleanTest.Core.BootElf.checks),
    ("BoundaryPayload", [("partition", SP1CleanTest.Alignment.Core.SparseBoundaryPayload.checkPartition)]),
    ("StockExecutionChain", [("guest", SP1CleanTest.Integration.StockExecutionChain.checkGuest)]),
    ("StockGlobalMemory", [("packed", fun _ => SP1CleanTest.Integration.StockGlobalMemory.checkGuest true),
      ("split", fun _ => SP1CleanTest.Integration.StockGlobalMemory.checkGuest false),
      ("hint", SP1CleanTest.Integration.StockGlobalMemory.checkHint),
      ("elf_inventory", SP1CleanTest.Integration.StockGlobalMemory.checkElf),
      ("elf_loader", SP1CleanTest.Integration.StockGlobalMemory.checkElfLoader),
      ("elf_public_output", SP1CleanTest.Integration.StockGlobalMemory.checkElfPublicOutput),
      ("program_setup", SP1CleanTest.Integration.StockGlobalMemory.checkProgramSetup),
      ("pages", SP1CleanTest.Integration.StockGlobalMemory.checkPages),
      ("exceptional_digest", SP1CleanTest.Integration.StockGlobalMemory.checkExceptional)])]

private def tier (suite : String) : String :=
  match suite with
  | "LocalCore" | "StockPreprocessing" => "smoke"
  | "BootExecution" | "BootElf" => "boot"
  | "BoundaryPayload" => "boundary"
  | _ => "stock"

private def fullKey : IO Bool := do
  let data ← IO.FS.readFile "rust/sp1-comparison/tests/fixtures/public-output/core.json"
  let guest ← IO.ofExcept (Lean.Json.parse data)
  let bytes ← IO.ofExcept (guest.getObjValAs? (Array Nat) "elf")
  return SP1CleanTest.Integration.StockPreprocessing.checkFullKey ⟨bytes.map UInt8.ofNat⟩

/-- Run a named suite or case. No arguments run every regular regression. -/
public def main (args : List String) : IO UInt32 := do
  if args == ["--full-elf-key"] then
    let ok ← fullKey
    IO.println s!"{if ok then "PASS" else "FAIL"} StockPreprocessing.full_elf_key"
    return if ok then 0 else 1
  let mut failed := 0
  let mut names : List String := []
  for (suite, checks) in inventory do
    for (name, run) in checks do
      let key := s!"{suite}.{name}"
      if args == ["--list"] then
        IO.println s!"{tier suite} {key}"
      else unless args.isEmpty || args == ["--suite", tier suite] || args == ["--case", key] do
        continue
      if names.contains key then
        IO.eprintln s!"duplicate test: {key}"
        return 2
      names := key :: names
      if args == ["--list"] then continue
      let start ← IO.monoMsNow
      let passed := run ()
      let stop ← IO.monoMsNow
      IO.println s!"{if passed then "PASS" else "FAIL"} {key} ({stop - start} ms)"
      (← IO.getStdout).flush
      unless passed do failed := failed + 1
  if names.isEmpty then
    IO.eprintln "usage: sp1Checks [--list | --suite smoke|boot|boundary|stock | --case NAME | --full-elf-key]"
    return 2
  unless args == ["--list"] do IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
