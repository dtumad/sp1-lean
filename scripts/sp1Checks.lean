module

import SP1CleanTest.Integration.StockFixtures
import SP1CleanTest.Integration.StockPreprocessing
import SP1CleanTest.Alignment.Core.BootExecution
import SP1CleanTest.Alignment.Core.BootElf
import SP1CleanTest.Alignment.Core.LocalCore
import SP1CleanTest.Alignment.Core.SparseBoundaryPayload
import SP1CleanTest.Integration.StockExecutionChain
import SP1CleanTest.Integration.StockGlobalMemory

/-! # Compiled whole-assembly regression checks

The driver selects the suite before evaluating the checks or reading external data.
It prints one line per decision and exits with status 1 if any decision fails.
-/

open SP1CleanTest.Integration

private abbrev Checks := List (String × (Unit → IO Bool))

private def localChecks (checks : List (String × (Unit → Bool))) : Checks :=
  checks.map fun (name, test) => (name, fun _ => pure (test ()))

private def withFixture (name : String) (test : Lean.Json → Bool) (_ : Unit) : IO Bool := do
  return test (← StockFixtures.read name)

private def withGuestKey (test : ByteArray → Lean.Json → Bool) (_ : Unit) : IO Bool := do
  let file ← IO.ofExcept (StockFixtures.elfBytes (← StockFixtures.read "public-output/core.json"))
  return test file (← StockFixtures.read "public-output/key.json")

private def inventory : List (String × Checks) :=
  let chain := withFixture "commitment-chain.json"
  let memory := withFixture "global-memory-chain.json"
  [("StockPreprocessing", [("elf_key", withGuestKey StockPreprocessing.check)]),
    ("StockCommitmentChain", [
      ("released_base", chain (StockCommitmentChain.released .base)),
      ("released_mprotect", chain (StockCommitmentChain.released .mprotect)),
      ("coordinates_base", chain (StockCommitmentChain.coordinates .base)),
      ("coordinates_mprotect", chain (StockCommitmentChain.coordinates .mprotect)),
      ("independent", chain StockCommitmentChain.independent)]),
    ("LocalCore", localChecks SP1CleanTest.Core.LocalCore.checks),
    ("BootExecution", localChecks SP1CleanTest.Core.BootExecution.checks),
    ("BootElf", localChecks SP1CleanTest.Core.BootElf.checks),
    ("BoundaryPayload", localChecks SP1CleanTest.Alignment.Core.SparseBoundaryPayload.checks),
    ("StockExecutionChain", [("guest", chain StockExecutionChain.checkGuest)]),
    ("StockGlobalMemory", [
      ("packed", memory (StockGlobalMemory.checkGuest true)),
      ("split", memory (StockGlobalMemory.checkGuest false)),
      ("hint", withFixture "global-hint-chain.json" StockGlobalMemory.checkHint),
      ("elf_inventory", withFixture "global-elf-inventory.json" StockGlobalMemory.checkElf),
      ("elf_loader", withFixture "elf-loader.json" StockGlobalMemory.checkElfLoader),
      ("elf_public_output", withFixture "public-output/core.json" StockGlobalMemory.checkElfPublicOutput),
      ("program_setup", withFixture "program-setup.json" StockGlobalMemory.checkProgramSetup),
      ("pages", withFixture "global-page-records.json" StockGlobalMemory.checkPages),
      ("exceptional_digest", fun _ => pure (StockGlobalMemory.checkExceptional ()))])]

private def tier (suite : String) : String :=
  match suite with
  | "LocalCore" | "StockPreprocessing" | "StockCommitmentChain" => "smoke"
  | "BootExecution" | "BootElf" => "boot"
  | "BoundaryPayload" => "boundary"
  | _ => "stock"

/-- Run a named suite or case. No arguments run every regular regression. -/
public def main (args : List String) : IO UInt32 := do
  if args == ["--full-elf-key"] then
    let ok ← withGuestKey StockPreprocessing.checkFullKey ()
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
      let passed ← run ()
      let stop ← IO.monoMsNow
      IO.println s!"{if passed then "PASS" else "FAIL"} {key} ({stop - start} ms)"
      (← IO.getStdout).flush
      unless passed do failed := failed + 1
  if names.isEmpty then
    IO.eprintln "usage: sp1Checks [--list | --suite smoke|boot|boundary|stock | --case NAME | --full-elf-key]"
    return 2
  unless args == ["--list"] do IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
