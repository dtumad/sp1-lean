module

import SP1CleanTest.Core.Keccak
import SP1CleanTest.Core.KeccakExport
import SP1CleanTest.Core.EnsembleExport
import SP1CleanTest.Core.SyscallCodeExport
import SP1CleanTest.Core.InstructionExport
import SP1CleanTest.Core.ByteProviderExport
import SP1CleanTest.Core.RangeProviderExport
import SP1CleanTest.Core.SystemExport
import SP1CleanTest.Core.SyscallExport
import SP1CleanTest.Core.HostControlExport
import SP1CleanTest.Core.SnapshotRegisterExport
import SP1CleanTest.Core.StaticProviderExport
import SP1CleanTest.Core.RamExport
import SP1CleanTest.Core.ProgramExport
import SP1CleanTest.Core.WriteAllocationExport
import SP1CleanTest.Core.HintSourceExport
import SP1CleanTest.Core.HintSnapshotGeneration
import SP1CleanTest.Core.WritePermissionExport
import SP1CleanTest.Alignment.Support.InstalledAssemblyExport
import SP1CleanTest.Alignment.Support.StoppedAssemblyFixture
import SP1CleanTest.Alignment.Support.HintReadAssemblyFixture
import SP1CleanTest.Alignment.Support.HaltAssemblyFixture
import SP1CleanTest.Alignment.Support.CommitAssemblyFixture
import SP1CleanTest.Alignment.Support.MixedAssemblyExport
import SP1CleanTest.Alignment.Support.BoundaryPayloadExport

/-! # Clean's built-in whole-ensemble Rust export fixture

Generated sources and Lean reference rows stay under the ignored .lake/ensemble-export tree.
The comparison script regenerates twice, checks the completion marker and compiles the output.
-/

open Lean SP1CleanTest.Core.EnsembleExport SP1CleanTest.Alignment.InstalledAssemblyReference
open SP1CleanTest.Core.ComponentExport (physicalReference)

private def expressionDegree : Expression (ZMod SP1Clean.SP1Prime) → ℕ
  | .var _ => 1
  | .const _ => 0
  | .add left right => max (expressionDegree left) (expressionDegree right)
  | .mul left right => expressionDegree left + expressionDegree right

private def installedReference : IO Json := do
  let context := SP1Clean.Audit.BranchEnsemble.context SP1Clean.Audit.BranchEnsemble.target
  let consumers := SP1Clean.Audit.BranchEnsemble.consumerSeeds
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size (ZMod SP1Clean.SP1Prime) := ⟨input, rfl⟩
  let some branchHint := prepared.samples[18]?
    | throw (IO.userError "installed assembly has no branch input")
  let changed := Vector.ofFn fun index : Fin input.size =>
    input[index] + if index.val == branchHint.offset then 1 else 0
  let header := SP1Clean.Audit.BranchEnsemble.header
  let cases ← [
      ("active-branch", header, base, true),
      ("wrong-final-pc", { header with final_pc0 := header.final_pc0 + 4 }, base, false),
      ("changed-branch-input", header, changed, false)].mapM
      fun (name, publicInput, privateInput, expected) =>
        installedCase context prepared name publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context),
    ("compilerBranchRow", toJson (SP1Clean.Audit.BranchCompilerRoundTrip.row.map (·.val)))]

private def installedIdentityReference (context : SP1Clean.Export.InstalledAssembly.Context)
    (header : SP1Clean.SP1PublicIO (ZMod SP1Clean.SP1Prime)) (label : String) : IO Json := do
  let consumers := SP1CleanTest.Alignment.InstalledAssembly.emptyConsumers context
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size (ZMod SP1Clean.SP1Prime) := ⟨input, rfl⟩
  let some terminal := prepared.samples.find?
      (fun hint => hint.key == (SP1Clean.HostCommitBoundary.terminal (p := SP1Clean.SP1Prime) false).name)
    | throw (IO.userError "installed assembly has no commitment terminal")
  let changed := Vector.ofFn fun index : Fin input.size =>
    input[index] + if index.val == terminal.offset then 1 else 0
  let cases ← [
      (label, header, base, true),
      ("wrong-initial-clock", { header with init_clk_0_16 := header.init_clk_0_16 + 1 }, base, false),
      ("wrong-final-clock", { header with final_clk_0_16 := header.final_clk_0_16 + 1 }, base, false),
      ("wrong-final-pc", { header with final_pc0 := header.final_pc0 + 4 }, base, false),
      ("nonzero-exit", { header with exit_code := 1 }, base, false),
      ("changed-bank-terminal", header, changed, false)].mapM
      fun (name, publicInput, privateInput, expected) =>
        installedCase context prepared name publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context)]

private def installedHintReadReference (context : SP1Clean.Export.InstalledAssembly.Context)
    (consumers : List SP1CleanTest.Alignment.InstalledAssembly.Seed) (length : ℕ) : IO Json := do
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size (ZMod SP1Clean.SP1Prime) := ⟨input, rfl⟩
  let hints := prepared.samples
  let some registers := hints[94]?
    | throw (IO.userError "HINT_READ assembly has no register target checker")
  let some ram := hints[95]?
    | throw (IO.userError "HINT_READ assembly has no RAM target checker")
  let some terminal := hints.find? (·.key == SP1Clean.HostHintQueueTerminal.tableName)
    | throw (IO.userError "HINT_READ assembly has no private queue terminal")
  let some words := hints[84]?
    | throw (IO.userError "HINT_READ assembly has no nonfinal word consumer")
  let replace (column : ℕ) (value : ZMod SP1Clean.SP1Prime) := Vector.ofFn fun index : Fin input.size =>
    if index.val == column then value else input[index]
  let header := SP1CleanTest.Alignment.HintReadAssembly.header
  let cases ← [
      (s!"active-hint-read-{length}", header, base, true),
      ("wrong-final-clock", { header with final_clk_0_16 := header.final_clk_0_16 + 1 }, base, false),
      ("disabled-real-register-check", header, replace (registers.offset + registers.width - 1) 0, false),
      ("nonboolean-register-activity", header, replace (registers.offset + registers.width - 1) 2, false),
      ("wrong-target-ram-value", header, replace (ram.offset + 5) 0, false),
      ("disabled-real-word", header, replace (words.offset + words.width - 1) 0, false),
      ("nonboolean-word-activity", header, replace (words.offset + words.width - 1) 2, false),
      ("wrong-private-hint-clock", header, replace (terminal.offset + 1) 8, false),
      ("out-of-range-private-clock-limb", header, replace terminal.offset (2 ^ 24), false)].mapM
      fun (name, publicInput, privateInput, expected) =>
        installedCase context prepared name publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context)]

private def installedHaltReference (context : SP1Clean.Export.InstalledAssembly.Context)
    (consumers : List SP1CleanTest.Alignment.InstalledAssembly.Seed) (exit : ℕ) : IO Json := do
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size (ZMod SP1Clean.SP1Prime) := ⟨input, rfl⟩
  let header := SP1CleanTest.Alignment.HaltAssembly.header exit
  let cases ← [
      (s!"active-halt-{exit}", header, base, true),
      ("wrong-exit-code", { header with exit_code := header.exit_code + 1 }, base, false),
      ("wrong-final-clock", { header with final_clk_0_16 := header.final_clk_0_16 + 1 }, base, false),
      ("continuing-pc", { header with final_pc0 := 4, final_pc1 := 2 }, base, false),
      ("changed-commit-flag", { header with commitSyscall := 1 }, base, false),
      ("changed-deferred-flag", { header with commitDeferredSyscall := 1 }, base, false),
      ("changed-deferred-word", { header with deferredProofsDigest := header.deferredProofsDigest.set 7 1 }, base, false),
      ("changed-undeclared-public-word", { header with committed_value_digest := header.committed_value_digest.set 31 1 }, base, false)].mapM
      fun (name, publicInput, privateInput, expected) =>
        installedCase context prepared name publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context)]

private def installedCommitReference (context : SP1Clean.Export.InstalledAssembly.Context)
    (consumers : List SP1CleanTest.Alignment.InstalledAssembly.Seed)
    (header : SP1Clean.SP1PublicIO (ZMod SP1Clean.SP1Prime)) (name : String) : IO Json := do
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size (ZMod SP1Clean.SP1Prime) := ⟨input, rfl⟩
  let some handler := prepared.samples.find?
      (fun hint => hint.rows > 0 && (hint.key.startsWith "sp1.native.commit." ||
        hint.key.startsWith "sp1.native.commit_deferred."))
    | throw (IO.userError "commit assembly has no active handler")
  let replace (column : ℕ) (value : ZMod SP1Clean.SP1Prime) := Vector.ofFn fun index : Fin input.size =>
    if index.val == column then value else input[index]
  let cases ← [
      (name, header, base, true),
      ("wrong-final-clock", { header with final_clk_0_16 := header.final_clk_0_16 + 1 }, base, false),
      ("changed-commit-flag", { header with commitSyscall := 1 - header.commitSyscall }, base, false),
      ("changed-deferred-flag", { header with commitDeferredSyscall := 1 - header.commitDeferredSyscall }, base, false),
      ("changed-public-byte", { header with committed_value_digest := header.committed_value_digest.set 31 (header.committed_value_digest[31] + 1) }, base, false),
      ("changed-deferred-word", { header with deferredProofsDigest := header.deferredProofsDigest.set 7 (header.deferredProofsDigest[7] + 1) }, base, false),
      ("disabled-declaration", header, replace (handler.offset + handler.width - 1) 0, false),
      ("nonboolean-declaration", header, replace (handler.offset + handler.width - 1) 2, false),
      ("changed-declaration-word", header, replace (handler.offset + 10) 42, false)].mapM
      fun (label, publicInput, privateInput, expected) =>
        installedCase context prepared label publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context)]

private def installedWideReference : IO Json := do
  let context := SP1CleanTest.Alignment.StoppedAssembly.wide
  let (context, consumers, header) ← IO.ofExcept <| SP1CleanTest.Alignment.HostProgram.finish
    context.image context.source context.commitments (SP1CleanTest.Alignment.HostProgram.start context.source)
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let base : fields input.size (ZMod SP1Clean.SP1Prime) := ⟨input, rfl⟩
  let hints := prepared.samples
  let terminal (deferred : Bool) : IO Air.Flat.HintTable := do
    let name := (SP1Clean.HostCommitBoundary.terminal (p := SP1Clean.SP1Prime) deferred).name
    let some hint := hints.find? (fun hint => hint.key == name)
      | throw (IO.userError s!"stopped assembly has no terminal {name}")
    return hint
  let committed ← terminal false
  let deferred ← terminal true
  let erase (hint : Air.Flat.HintTable) := Vector.ofFn fun index : Fin input.size =>
    if hint.offset ≤ index.val && index.val < hint.offset + hint.width then 0 else input[index]
  let changedClock := Vector.ofFn fun index : Fin input.size =>
    input[index] + if index.val == committed.offset then 1 else 0
  -- The immutable statement binds even slots that have no call in this segment.
  let changedDigest := { header with committed_value_digest := header.committed_value_digest.set 0 18 }
  let cases ← [
      ("stopped-wide-nonzero-banks", header, base, true),
      ("optional-exit-is-not-public-exit", { header with exit_code := 65536 }, base, false),
      ("changed-public-digest-byte", changedDigest, base, false),
      ("zeroed-committed-terminal", header, erase committed, false),
      ("zeroed-deferred-terminal", header, erase deferred, false),
      ("changed-terminal-clock", header, changedClock, false)].mapM
      fun (name, publicInput, privateInput, expected) =>
        installedCase context prepared name publicInput privateInput expected
  return Json.mkObj [("cases", toJson cases), ("inventory", installedInventory context)]

private def installedChangedReference : IO Json := do
  let variants := [
    ("changed-stopped-code", SP1CleanTest.Alignment.StoppedAssembly.changedCode),
    ("restart-stopped", SP1CleanTest.Alignment.StoppedAssembly.restarted)]
  let cases ← variants.mapM fun (name, context) => do
    let consumers := SP1CleanTest.Alignment.InstalledAssembly.emptyConsumers context
    let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    let input := prepared.data
    installedCase context prepared name SP1CleanTest.Alignment.StoppedAssembly.wideHeader
      ⟨input, rfl⟩ false
  return Json.mkObj [("cases", toJson cases),
    ("inventory", installedInventory SP1CleanTest.Alignment.StoppedAssembly.changedCode)]

private def installedFabricatedReference : IO Json := do
  let context := SP1CleanTest.Alignment.StoppedAssembly.fabricatedHalt
  let consumers := SP1CleanTest.Alignment.InstalledAssembly.emptyConsumers context
  let prepared ← match SP1CleanTest.Alignment.InstalledAssemblyExport.prepare context consumers with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let input := prepared.data
  let sample ← installedCase context prepared "invent-halt-zero"
    SP1CleanTest.Alignment.StoppedAssembly.header ⟨input, rfl⟩ false
  return Json.mkObj [("cases", toJson [sample]), ("inventory", installedInventory context)]

private def programReference (image : SP1Clean.Semantics.ProgramImage) {n : ℕ}
    (requests : SP1CleanTest.Core.ProgramExport.Requests n (ZMod SP1Clean.SP1Prime)) : IO Json := do
  match SP1CleanTest.Core.ProgramExport.generate image requests with
  | .error message => throw (IO.userError message)
  | .ok witness =>
    unless (SP1CleanTest.Core.ProgramExport.description image n).checkWitness witness do
      throw (IO.userError "fixed Program witness failed raw acceptance")
    return Json.mkObj [("publicInput", toJson ((toElements requests).toList.map (·.val))),
      ("witness", physicalReference witness)]

private def componentMetrics (component : Air.Flat.Component (ZMod SP1Clean.SP1Prime)) : Json :=
  let constraints := component.rowOperations.constraints
  Json.mkObj [("name", toJson component.circuit.name), ("width", toJson component.width),
    ("constraints", toJson constraints.length),
    ("degreeBound", toJson ((constraints.map expressionDegree).foldl max 0))]

private def permissionReference (rom : SP1Clean.Semantics.ProgramImage) (empty : Bool) : IO Json := do
  let cases ← SP1CleanTest.Core.WritePermissionExport.cases.mapM fun (name, requests, expected) => do
    let expected := if empty then requests.toList.all (fun address =>
      address.toList.all (fun limb => limb.val < 65536)) else expected
    let fields := [("name", toJson name), ("publicInput", toJson ((toElements requests).toList.map (·.val))),
      ("accepted", toJson expected)]
    match SP1CleanTest.Core.WritePermissionExport.generate rom requests with
    | .error message =>
      if expected then throw (IO.userError s!"permission {name}: {message}")
      pure (Json.mkObj (fields ++ [("error", toJson message)]))
    | .ok witness =>
      unless (SP1CleanTest.Core.WritePermissionExport.description rom).checkWitness witness == expected do
        throw (IO.userError s!"unexpected permission acceptance: {name}")
      pure (Json.mkObj (fields ++ [("witness", physicalReference witness)]))
  return toJson cases

private def hintCases {Row : TypeMap} [ProvableType Row]
    (samples : List (Row (ZMod SP1Clean.SP1Prime))) :
    List (String × List (Row (ZMod SP1Clean.SP1Prime)) × Bool) :=
  let zero := fromElements (Vector.replicate (size Row) 0)
  let first := samples.headD zero
  samples.zipIdx.map (fun (record, index) => (s!"record-{index}", [record, record], true)) ++
    [("mixed", [first, samples.getLastD zero], true)] ++
    (List.finRange (size Row)).map (fun (index : Fin (size Row)) =>
      let changed := fromElements ((toElements first).set index.val ((toElements first)[index] + 1))
      (s!"forged-{index.val}", [first, changed], false)) ++ [("padding", [zero, zero], false)]

private def hintReference {Row : TypeMap} [ProvableType Row]
    (source : SP1CleanTest.Core.HintSourceExport.Source Row)
    (cases : List (String × List (Row (ZMod SP1Clean.SP1Prime)) × Bool)) : IO Json := do
  let results ← cases.mapM fun (name, requests, expected) => do
    let fields := [("name", toJson name),
      ("publicInput", toJson (requests.flatMap fun row => (toElements row).toList.map (·.val))),
      ("accepted", toJson expected)]
    match SP1CleanTest.Core.HintSourceExport.generate source requests with
    | .error message =>
      if expected then throw (IO.userError s!"hint {name}: {message}")
      pure (Json.mkObj (fields ++ [("error", toJson message)]))
    | .ok witness =>
      unless (SP1CleanTest.Core.HintSourceExport.description source requests.length).checkWitness
          witness == expected do
        throw (IO.userError s!"unexpected hint acceptance: {name}")
      pure (Json.mkObj (fields ++ [("witness", physicalReference witness)]))
  return toJson results

private def hintReferences : IO Json := do
  let hints := SP1CleanTest.Core.HintSourceExport.hints
  let nodes := SP1Clean.Semantics.HintQueue.sourceRows (p := SP1Clean.SP1Prime) hints
  let words := SP1Clean.Semantics.HintQueue.sourceWordRows (p := SP1Clean.SP1Prime) hints
  let nodeCases := hintCases nodes
  let wordCases := hintCases words
  return Json.mkObj [
    ("nodes", ← hintReference (SP1CleanTest.Core.HintSourceExport.nodes hints) nodeCases),
    ("words", ← hintReference (SP1CleanTest.Core.HintSourceExport.words hints) wordCases),
    ("nodes_empty", ← hintReference (SP1CleanTest.Core.HintSourceExport.nodes [])
      (nodeCases.map fun (name, rows, _) => (name, rows, false))),
    ("words_empty", ← hintReference (SP1CleanTest.Core.HintSourceExport.words [])
      (wordCases.map fun (name, rows, _) => (name, rows, false))),
    ("nodes_unused", ← hintReference (SP1CleanTest.Core.HintSourceExport.nodes hints) [("unused", [], true)]),
    ("words_unused", ← hintReference (SP1CleanTest.Core.HintSourceExport.words hints) [("unused", [], true)])]

private def exportEnsembleFixture : IO Unit := do
  let out := System.FilePath.mk
    ((← IO.getEnv "ENSEMBLE_EXPORT_OUT").getD ".lake/ensemble-export/manual")
  IO.FS.createDirAll out
  let shared ← IO.mkRef ({} : SP1CleanTest.Alignment.SharedAssemblyExport.State)
  SP1CleanTest.Alignment.MixedAssemblyExport.write shared out
  let opcodes := SP1Clean.Semantics.Opcode.all.map fun opcode => Json.mkObj [
    ("constructor", toJson (reprStr opcode)), ("discriminant", toJson opcode.toNat)]
  IO.FS.writeFile (out / "opcodes.reference.json") ((toJson opcodes).compress ++ "\n")
  let context := SP1Clean.Audit.BranchEnsemble.context SP1Clean.Audit.BranchEnsemble.target
  let identity := SP1Clean.Audit.BranchEnsemble.context SP1Clean.Audit.BranchEnsemble.source
  for (name, instanceContext, consumers) in [
      ("installed_assembly", context, SP1Clean.Audit.BranchEnsemble.consumerSeeds),
      ("installed_empty", identity, SP1CleanTest.Alignment.InstalledAssembly.emptyConsumers identity)] do
    let installed ← match SP1CleanTest.Alignment.InstalledAssemblyExport.exportProgram instanceContext consumers with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    SP1CleanTest.Alignment.SharedAssemblyExport.write shared out name installed
  IO.FS.writeFile (out / "installed_assembly.reference.json") ((← installedReference).compress ++ "\n")
  IO.FS.writeFile (out / "installed_empty.reference.json")
    ((← installedIdentityReference identity SP1Clean.Audit.BranchEnsemble.identityHeader
      "empty-local").compress ++ "\n")
  for (name, context) in [
      ("installed_stopped_zero", SP1CleanTest.Alignment.StoppedAssembly.zero),
      ("installed_stopped_wide", SP1CleanTest.Alignment.StoppedAssembly.wide),
      ("installed_stopped_changed", SP1CleanTest.Alignment.StoppedAssembly.changedCode),
      ("installed_fabricated_halt", SP1CleanTest.Alignment.StoppedAssembly.fabricatedHalt)] do
    let consumers := SP1CleanTest.Alignment.InstalledAssembly.emptyConsumers context
    let exported ← match SP1CleanTest.Alignment.InstalledAssemblyExport.exportProgram context consumers with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    if name == "installed_stopped_changed" then
      let restarted := SP1CleanTest.Alignment.StoppedAssembly.restarted
      let restartedConsumers := SP1CleanTest.Alignment.InstalledAssembly.emptyConsumers restarted
      let restartedExport ← match SP1CleanTest.Alignment.InstalledAssemblyExport.exportProgram restarted restartedConsumers with
        | .ok value => pure value
        | .error message => throw (IO.userError message)
      unless Backends.Plonky3.Print.programToRustFile exported ==
          Backends.Plonky3.Print.programToRustFile restartedExport do
        throw (IO.userError "changed-code and restarted instances no longer have identical full exports")
    SP1CleanTest.Alignment.SharedAssemblyExport.write shared out name exported
  IO.FS.writeFile (out / "installed_stopped_zero.reference.json")
    ((← installedIdentityReference SP1CleanTest.Alignment.StoppedAssembly.zero
      SP1CleanTest.Alignment.StoppedAssembly.header "stopped-zero").compress ++ "\n")
  IO.FS.writeFile (out / "installed_stopped_wide.reference.json")
    ((← installedWideReference).compress ++ "\n")
  IO.FS.writeFile (out / "installed_stopped_changed.reference.json")
    ((← installedChangedReference).compress ++ "\n")
  IO.FS.writeFile (out / "installed_fabricated_halt.reference.json")
    ((← installedFabricatedReference).compress ++ "\n")
  for (name, length) in [("installed_hint_read", 16), ("installed_hint_word_padding", 24)] do
    let (hintContext, hintConsumers) ← match SP1CleanTest.Alignment.HintReadAssembly.prepare length with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    let hintExport ← match SP1CleanTest.Alignment.InstalledAssemblyExport.exportProgram hintContext hintConsumers with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    SP1CleanTest.Alignment.SharedAssemblyExport.write shared out name hintExport
    IO.FS.writeFile (out / (name ++ ".reference.json"))
      ((← installedHintReadReference hintContext hintConsumers length).compress ++ "\n")
  for (name, exit) in [("installed_halt_zero", 0), ("installed_halt_wide", 65536),
      ("installed_halt_max", SP1Clean.SP1Prime - 1)] do
    let (haltContext, haltConsumers) ← match SP1CleanTest.Alignment.HaltAssembly.prepare exit with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    let haltExport ← match SP1CleanTest.Alignment.InstalledAssemblyExport.exportProgram haltContext haltConsumers with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    SP1CleanTest.Alignment.SharedAssemblyExport.write shared out name haltExport
    IO.FS.writeFile (out / (name ++ ".reference.json"))
      ((← installedHaltReference haltContext haltConsumers exit).compress ++ "\n")
  for (name, allSlots, deferred, slot, stop) in [
      ("installed_commit_repeat", false, false, 7, false),
      ("installed_deferred_repeat", false, true, 7, false),
      ("installed_commit_partial_halt", false, false, 7, true),
      ("installed_commit_complete_halt", true, false, 0, true)] do
    let (context, consumers, header) ← match
        SP1CleanTest.Alignment.CommitAssembly.prepare allSlots deferred slot 131075 stop with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    let exported ← match SP1CleanTest.Alignment.InstalledAssemblyExport.exportProgram context consumers with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    SP1CleanTest.Alignment.SharedAssemblyExport.write shared out name exported
    IO.FS.writeFile (out / (name ++ ".reference.json"))
      ((← installedCommitReference context consumers header name).compress ++ "\n")
  SP1CleanTest.Alignment.BoundaryPayloadExport.write shared out
  SP1CleanTest.Alignment.SharedAssemblyExport.finish shared out
  let exported ← match rust with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  IO.FS.writeFile (out / "fixed_membership.rs") exported
  let keccakRows ← IO.ofExcept SP1CleanTest.Core.KeccakExport.physicalRows
  IO.FS.writeFile (out / "keccak_cpu.reference.json") ((toJson keccakRows.cpu).compress ++ "\n")
  IO.FS.writeFile (out / "keccak_controller.reference.json")
    ((toJson keccakRows.controllers).compress ++ "\n")
  IO.FS.writeFile (out / "keccak_rounds.reference.json")
    ((toJson keccakRows.rounds).compress ++ "\n")
  let keccakWords ← IO.ofExcept SP1CleanTest.Core.Keccak.guestWords
  IO.FS.writeFile (out / "keccak.reference.json") ((toJson keccakWords).compress ++ "\n")
  IO.FS.writeFile (out / "syscall_code_guard.reference.json")
    ((Json.mkObj [("cases", SP1CleanTest.Core.SyscallCodeExport.reference),
      ("metrics", componentMetrics SP1CleanTest.Core.SyscallCodeExport.component)]).compress ++ "\n")
  for (name, result) in SP1CleanTest.Core.InstructionExport.rustExports ++
      SP1CleanTest.Core.ByteProviderExport.rustExports ++
      SP1CleanTest.Core.RangeProviderExport.rustExports ++
      SP1CleanTest.Core.SystemExport.rustExports ++
      SP1CleanTest.Core.SyscallExport.rustExports ++
      SP1CleanTest.Core.HostControlExport.rustExports ++
      SP1CleanTest.Core.SyscallCodeExport.rustExports ++
      SP1CleanTest.Core.ProgramExport.rustExports ++
      SP1CleanTest.Core.WritePermissionExport.rustExports ++
      [("keccak_controller.rs", SP1CleanTest.Core.KeccakExport.controllerRust),
       ("keccak_protected_controller.rs", SP1CleanTest.Core.KeccakExport.protectedControllerRust),
       ("keccak_permute.rs", SP1CleanTest.Core.KeccakExport.rust),
       ("hint_target_suffix.rs", SP1CleanTest.Core.HintSnapshotGeneration.rustExport)] ++
      SP1CleanTest.Core.HintSourceExport.rustExports ++
      SP1CleanTest.Core.SnapshotRegisterExport.rustExports ++
      SP1CleanTest.Core.SnapshotRegisterExport.Target.rustExports ++
      SP1CleanTest.Core.StaticProviderExport.rustExports ++
      SP1CleanTest.Core.RamExport.rustExports do
    let source ← match result with
      | .ok value => pure value
      | .error message => throw (IO.userError message)
    IO.FS.writeFile (out / name) source
  let (allocation, rows) ← IO.ofExcept SP1CleanTest.Core.WriteAllocationExport.fixture
  IO.FS.writeFile (out / "write_allocation.rs") allocation
  IO.FS.writeFile (out / "write_allocation.reference.json") (rows.compress ++ "\n")
  IO.FS.writeFile (out / "host_control.reference.json")
    (SP1CleanTest.Core.HostControlExport.reference.compress ++ "\n")
  let hints ← match SP1CleanTest.Core.HostControlExport.hintReference with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  IO.FS.writeFile (out / "host_hints.reference.json") (hints.compress ++ "\n")
  let programActive ← programReference SP1CleanTest.Core.ProgramExport.image
    SP1CleanTest.Core.ProgramExport.requests
  let programUnused ← programReference SP1CleanTest.Core.ProgramExport.image #v[]
  let programEmpty ← programReference SP1CleanTest.Core.ProgramExport.emptyImage #v[]
  let programSparse ← programReference SP1CleanTest.Core.ProgramExport.sparseImage
    SP1CleanTest.Core.ProgramExport.sparseRequests
  IO.FS.writeFile (out / "program_fixed.reference.json")
    ((Json.mkObj [("active", programActive), ("unused", programUnused), ("empty", programEmpty),
      ("sparse", programSparse)]).compress ++ "\n")
  IO.FS.writeFile (out / "hint_sources.reference.json") ((← hintReferences).compress ++ "\n")
  let permissions ← permissionReference SP1CleanTest.Core.WritePermissionExport.image false
  let emptyPermissions ← permissionReference SP1CleanTest.Core.WritePermissionExport.emptyImage true
  IO.FS.writeFile (out / "write_permission.reference.json")
    ((Json.mkObj [("rom", permissions), ("empty", emptyPermissions)]).compress ++ "\n")
  let cases ← ([7, 9, 8] : List Nat).mapM fun (value : Nat) => do
    let result ← match generate (Nat.cast value) with
      | .error message => pure <| Json.mkObj [
          ("publicInput", toJson value), ("accepted", toJson false), ("error", toJson message)]
      | .ok witness => do
          let accepted := description.checkWitness witness
          unless accepted do throw (IO.userError "generated witness failed raw acceptance")
          pure <| Json.mkObj [
            ("publicInput", toJson value), ("accepted", toJson accepted),
            ("tables", toJson (witness.tables.map fun table =>
              table.table.map fun row => row.map (·.val))),
            ("interactionCount", toJson witness.interactions.length)]
    pure result
  IO.FS.writeFile (out / "fixed_membership.reference.json") ((toJson cases).compress ++ "\n")
  let registerCases ← SP1CleanTest.Core.SnapshotRegisterExport.cases.mapM
      fun (name, requests, expected) => do
    let fields := [("name", toJson name),
      ("publicInput", toJson ((toElements requests).toArray.map (·.val))),
      ("accepted", toJson expected)]
    match SP1CleanTest.Core.SnapshotRegisterExport.generate requests with
    | .error message =>
      if expected then throw (IO.userError s!"{name}: {message}")
      pure <| Json.mkObj (fields ++ [("error", toJson message)])
    | .ok witness =>
      unless expected && SP1CleanTest.Core.SnapshotRegisterExport.description.checkWitness
          witness do
        throw (IO.userError s!"unexpected source-register acceptance: {name}")
      pure <| Json.mkObj (fields ++ [("witness", physicalReference witness)])
  let empty ← match SP1CleanTest.Core.SnapshotRegisterExport.generateEmpty with
    | .error message => throw (IO.userError message)
    | .ok witness =>
      unless SP1CleanTest.Core.SnapshotRegisterExport.emptyDescription.checkWitness
          witness do
        throw (IO.userError "unused fixed provider failed raw acceptance")
      pure (physicalReference witness)
  IO.FS.writeFile (out / "snapshot_registers.reference.json")
    ((Json.mkObj [("cases", toJson registerCases), ("empty", empty)]).compress ++ "\n")
  let targetCases ← SP1CleanTest.Core.SnapshotRegisterExport.Target.cases.mapM
      fun (name, requests, expected) => do
    let fields := [("name", toJson name),
      ("publicInput", toJson ((toElements requests).toArray.map (·.val))),
      ("accepted", toJson expected)]
    match SP1CleanTest.Core.SnapshotRegisterExport.Target.generate requests with
    | .error message =>
      if expected then throw (IO.userError s!"{name}: {message}")
      pure <| Json.mkObj (fields ++ [("error", toJson message)])
    | .ok witness =>
      unless SP1CleanTest.Core.SnapshotRegisterExport.Target.description.checkWitness
          witness == expected do
        throw (IO.userError s!"unexpected target-register acceptance: {name}")
      pure <| Json.mkObj (fields ++ [("witness", physicalReference witness)])
  let targetEmpty ← match SP1CleanTest.Core.SnapshotRegisterExport.Target.generateEmpty with
    | .error message => throw (IO.userError message)
    | .ok witness =>
      unless SP1CleanTest.Core.SnapshotRegisterExport.Target.emptyDescription.checkWitness
          witness do
        throw (IO.userError "unused target provider failed raw acceptance")
      pure (physicalReference witness)
  IO.FS.writeFile (out / "target_registers.reference.json")
    ((Json.mkObj [("cases", toJson targetCases), ("empty", targetEmpty)]).compress ++ "\n")
  let staticFixtures ← SP1CleanTest.Core.StaticProviderExport.fixtures.mapM fun fixture => do
    let name := fixture.name
    let rows := fixture.rows
    let cases ← SP1CleanTest.Core.StaticProviderExport.requests.mapM fun request => do
      let expected := rows.contains request[0] && rows.contains request[1]
      let fields := [("publicInput", toJson ((toElements request).toArray.map (·.val))),
        ("accepted", toJson expected)]
      match SP1CleanTest.Core.StaticProviderExport.generate fixture request with
      | .error message =>
        if expected then throw (IO.userError s!"{name}: {message}")
        pure <| Json.mkObj (fields ++ [("error", toJson message)])
      | .ok witness =>
        unless expected && (SP1CleanTest.Core.StaticProviderExport.description fixture).checkWitness
            witness do
          throw (IO.userError s!"unexpected padded membership acceptance: {name}")
        pure <| Json.mkObj (fields ++ [("witness", physicalReference witness)])
    let unused ← match SP1CleanTest.Core.StaticProviderExport.generateEmpty fixture with
      | .error message => throw (IO.userError s!"{name}: {message}")
      | .ok witness =>
        unless (SP1CleanTest.Core.StaticProviderExport.emptyDescription fixture).checkWitness
            witness do
          throw (IO.userError s!"unused padded provider failed: {name}")
        pure (physicalReference witness)
    pure <| Json.mkObj [("name", toJson name), ("cases", toJson cases), ("unused", unused)]
  IO.FS.writeFile (out / "static_membership.reference.json") ((toJson staticFixtures).compress ++ "\n")
  let ramFixtures ← ["sp1.native.initial_memory", "sp1.native.target_memory"].mapM fun name => do
    let cases ← SP1CleanTest.Core.RamExport.cases.mapM fun (label, requests, expected) => do
      let fields := [("name", toJson label),
        ("publicInput", toJson ((toElements requests).toArray.map (·.val))),
        ("accepted", toJson expected)]
      match SP1CleanTest.Core.RamExport.generate name requests with
      | .error message =>
        if expected then throw (IO.userError s!"{label}: {message}")
        pure <| Json.mkObj (fields ++ [("error", toJson message)])
      | .ok witness =>
        unless expected && (SP1CleanTest.Core.RamExport.description name).checkWitness
            witness do
          throw (IO.userError s!"unexpected RAM membership acceptance: {label}")
        pure <| Json.mkObj (fields ++ [("witness", physicalReference witness)])
    pure (name, toJson cases)
  IO.FS.writeFile (out / "ram_membership.reference.json") ((Json.mkObj ramFixtures).compress ++ "\n")
  let ramRows := SP1CleanTest.Core.RamExport.rowCases.map fun (name, component, inputs) =>
    (name, toJson (inputs.map fun cells =>
      let input := fromElements (Vector.ofFn fun index => cells[index.val]?.getD 0)
      let row := component.buildRow input (.empty _) (ProverHint.empty _)
      let env := Environment.fromArray row (.empty _)
      Json.mkObj [("input", toJson (cells.map (·.val))), ("row", toJson (row.map (·.val))),
        ("interactions", toJson (component.rowOperations.interactionValues env |>.map fun entry =>
          Json.mkObj [("channel", toJson entry.channel.name),
            ("message", toJson (entry.msg.map (·.val))),
            ("multiplicity", toJson entry.signedMult.val), ("direction", toJson (if entry.direction == .pull then "pull" else "push"))]))]))
  IO.FS.writeFile (out / "ram_rows.reference.json") ((Json.mkObj ramRows).compress ++ "\n")
  IO.println "EXPORTED ensemble Rust and Lean reference cases"

/-- Run the same built-in exporter and checked native references as a Lake executable. -/
public def main : IO Unit := exportEnsembleFixture
