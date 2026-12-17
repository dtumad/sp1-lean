module

public import SP1Clean.Proofs.Chips.OrderedSnapshotProvider
public import SP1CleanTest.Core.InitialMemoryLookup
import SP1Clean.Soundness.SnapshotMemoryEnsemble
import SP1Clean.Soundness.FinalMemoryEnsemble
public import SP1Clean.Soundness.LocalCoreBoundaries

/-! # Initial/final records and ordered-key AIR regressions

These checks execute the actual witness programs, evaluate every assertion and initial-image
lookup, and validate every nonzero Byte interaction against the byte-op semantics. Memory and
ordering interactions are retained for the separate whole-ensemble balance argument.
-/

public section

namespace SP1CleanTest.Core.MemoryBoundary

open Circuit SP1Clean SP1Clean.Semantics

private def image : ProgramImage :=
  ⟨[(65536, 0x00000013)], 65536, [(65543, 171), (131071, 255)]⟩

private instance byteDecidable (op : ByteOpcode) (a b c : SP1Field) : Decidable (op.constrain a b c) := by
  cases op <;> unfold ByteOpcode.constrain <;> infer_instance

private def byteValid (values : List SP1Field) : Bool :=
  match values with
  | [opcode, a, b, c] =>
    [ByteOpcode.AND, .OR, .XOR, .U8Range, .LTU, .MSB, .Range].any fun op =>
      opcode == (op.idx : SP1Field) && decide (op.constrain a b c)
  | _ => false

private def evaluate {Input : TypeMap} [ProvableType Input]
    (program : Var Input SP1Field → Circuit SP1Field (Var Channels.MemoryMsg SP1Field))
    (input : Input SP1Field) : Bool × List SP1Field :=
  let circuit := program (varFromOffset Input 0)
  let env := (circuit.proverEnvironment (.empty _) (ProverHint.empty SP1Field) (toElements input).toList).toEnvironment
  let operations := (circuit.operations (size Input)).toFlat
  let bytes := (FlatOperation.interactions operations).all fun interaction =>
    interaction.channel.name != "SP1Byte" || env interaction.mult == 0 ||
      byteValid (interaction.msg.map env).toList
  (InitialMemoryLookup.localConstraints image.initialMemory (2 ^ 48) env operations && bytes,
    (toElements (ProvableType.eval env (circuit.output (size Input)))).toList)

private def word (address : ℕ) : Word SP1Field := bitVecToWord (BitVec.ofNat 64 address)

/-- The image's memory as a local source snapshot, with zero registers. -/
private def snapshot : MemorySnapshot := ⟨Vector.replicate 32 0, image.initialMemory⟩

private def initChannel : String := Soundness.SnapshotMemoryEnsemble.channelName

private def initRam := OrderedSnapshotProvider.ramCircuit (p := SP1Prime) initChannel snapshot

private def initRegister := OrderedSnapshotProvider.registerCircuit (p := SP1Prime) initChannel snapshot

private def ramInput (previous address current : ℕ) :
    OrderedSnapshotProvider.Inputs Word SP1Field :=
  (⟨word address,
    OrderedBoundary.populate (word previous) (word current)⟩, 1)

private def registerInput (previous index current : ℕ) :
    OrderedSnapshotProvider.Inputs SnapshotRegisterProvider.Inputs SP1Field :=
  (⟨⟨index, word 0⟩, OrderedBoundary.populate (word previous) (word current)⟩, 1)

/-- Equal/reversed links and reserved or misaligned RAM fail the AIR. An out-of-range register
index fails fixed register-table membership instead (`SnapshotBoundary.rejectsForgedRegisters`). -/
theorem rejectsInvalidBoundaryRows :
    [(evaluate initRam.main (ramInput 65537 65536 65537)).1,
     (evaluate initRam.main (ramInput 65538 65536 65537)).1,
     (evaluate initRam.main (ramInput 0 32 33)).1,
     (evaluate initRam.main (ramInput 0 65537 65538)).1] =
      [false, false, false, false] := by native_decide

private def controlRow {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (program : Var Input SP1Field → Circuit SP1Field (Var Output SP1Field)) (input : Input SP1Field)
    (channelName : String := initChannel) :
    Bool × List (List SP1Field × SP1Field) :=
  let circuit := program (varFromOffset Input 0)
  let env := (circuit.proverEnvironment (.empty _) (ProverHint.empty SP1Field) (toElements input).toList).toEnvironment
  let operations := (circuit.operations (size Input)).toFlat
  let interactions := FlatOperation.interactions operations
  let bytes := interactions.all fun interaction =>
    interaction.channel.name != "SP1Byte" || env interaction.mult == 0 ||
      byteValid (interaction.msg.map env).toList
  (InitialMemoryLookup.localConstraints image.initialMemory (2 ^ 48) env operations && bytes,
    (interactions.filter (fun interaction => interaction.channel.name == channelName)).map
      (fun interaction => ((interaction.msg.map env).toList, (interaction.eval env).signedMult)))

private def controlValid (rows : List (Bool × List (List SP1Field × SP1Field))) : Bool :=
  let interactions := rows.flatMap Prod.snd
  rows.all Prod.fst && decide (interactions.length < SP1Prime) &&
    interactions.all fun (message, _) =>
      ((interactions.filter (fun interaction => interaction.1 == message)).map Prod.snd).sum == 0

private def verifierRow : Bool × List (List SP1Field × SP1Field) :=
  controlRow (OrderedBoundaryVerifier.circuit initChannel
    (Soundness.OrderedMemoryEnsemble.startKey (p := SP1Prime))
    Soundness.OrderedMemoryEnsemble.endKey).main ()

private def terminalRow (previous : ℕ) : Bool × List (List SP1Field × SP1Field) :=
  controlRow (OrderedBoundaryEnd.circuit initChannel
    (Soundness.OrderedMemoryEnsemble.endKey (p := SP1Prime))).main
      (OrderedBoundaryEnd.populate (word previous) Soundness.OrderedMemoryEnsemble.endKey)

private def initRegisterRow (previous index : ℕ) :=
  controlRow initRegister.main (registerInput previous index (index + 1))

/-- info: exportable ✓ (128 witness cells) -/
#guard_msgs in
#assert_exportable (OrderedBoundaryEnd.circuit (p := SP1Prime) initChannel
  Soundness.OrderedMemoryEnsemble.endKey)

/-- info: exportable ✓ (0 witness cells) -/
#guard_msgs in
#assert_exportable (OrderedBoundaryVerifier.circuit (p := SP1Prime) initChannel
  Soundness.OrderedMemoryEnsemble.startKey Soundness.OrderedMemoryEnsemble.endKey)

/-- The actual fixed verifier and terminal balance an empty inventory without padding rows. -/
theorem emptyInventory : controlValid [verifierRow, terminalRow 0] = true := by native_decide

/-- Register and RAM rows coordinate through their actual shared ledger, independent of physical order. -/
theorem mixedInventory : controlValid
    [verifierRow, initRegisterRow 1 31, initRegisterRow 0 0,
      controlRow initRam.main (ramInput 32 65536 65537),
      terminalRow 65537] = true := by native_decide

/-- Missing/duplicate terminal rows, duplicate initial records, and a disconnected strict row
fail actual control balance, even though each provider's value is locally authentic. -/
theorem rejectsMalformedInventories :
    [controlValid [verifierRow],
     controlValid [verifierRow, terminalRow 0, terminalRow 0],
     controlValid [verifierRow, initRegisterRow 0 0, initRegisterRow 0 0, terminalRow 1],
     controlValid [verifierRow, initRegisterRow 0 0, initRegisterRow 2 3, terminalRow 1],
     controlValid [verifierRow, terminalRow (2 ^ 48 + 1)]] =
       [false, false, false, false, false] := by native_decide

private def finalRecord (address value clock : ℕ) : Channels.MemoryMsg SP1Field :=
  ⟨((clock / 4 : ℕ) : SP1Field), ((clock % 4 : ℕ) : SP1Field), (word address)[0], (word address)[1], (word address)[2],
    word value⟩

private def finalInput (previous address current value clock : ℕ) :
    OrderedMemoryProvider.RowInput Channels.MemoryMsg SP1Field :=
  (⟨finalRecord address value clock, OrderedBoundary.populate (word previous) (word current)⟩, 1)

private def finalVerifierRow :=
  controlRow (OrderedBoundaryVerifier.circuit OrderedFinalProvider.channelName
    (Soundness.OrderedMemoryEnsemble.startKey (p := SP1Prime))
    Soundness.OrderedMemoryEnsemble.endKey).main () OrderedFinalProvider.channelName

private def finalTerminalRow (previous : ℕ) :=
  controlRow (OrderedBoundaryEnd.circuit OrderedFinalProvider.channelName
    (Soundness.OrderedMemoryEnsemble.endKey (p := SP1Prime))).main
      (OrderedBoundaryEnd.populate (word previous) Soundness.OrderedMemoryEnsemble.endKey)
      OrderedFinalProvider.channelName

private def finalRegisterRow (previous index : ℕ) :=
  controlRow OrderedFinalProvider.registerCircuit.main
    (finalInput previous index (index + 1) 9 16) OrderedFinalProvider.channelName

/-- info: exportable ✓ (133 witness cells) -/
#guard_msgs in
#assert_exportable (OrderedFinalProvider.registerCircuit (p := SP1Prime))

/-- info: exportable ✓ (196 witness cells) -/
#guard_msgs in
#assert_exportable (OrderedFinalProvider.ramCircuit (p := SP1Prime))

/-- Finalizer constructors preserve every record field across the register range and RAM boundaries. -/
theorem constructedFinalRows :
    (List.range 32).all (fun index =>
      ((OrderedFinalProvider.populateRegister? 0 (finalRecord index (index + 7) 16)).map fun input =>
        evaluate OrderedFinalProvider.registerCircuit.main input ==
          (true, (toElements (finalRecord index (index + 7) 16)).toList)).getD false) &&
    [65536, 131064, 131072, 2 ^ 48 - 8].all (fun address =>
      ((OrderedFinalProvider.populateRam? 32 (finalRecord address 123 24)).map fun input =>
        evaluate OrderedFinalProvider.ramCircuit.main input ==
          (true, (toElements (finalRecord address 123 24)).toList)).getD false) = true := by
  native_decide

/-- Invalid final addresses and unrelated ordering keys fail the actual circuit constraints. -/
theorem rejectsInvalidFinalRows :
    [(evaluate OrderedFinalProvider.registerCircuit.main (finalInput 0 32 33 9 16)).1,
     (evaluate OrderedFinalProvider.registerCircuit.main (finalInput 0 65536 65537 9 16)).1,
     (evaluate OrderedFinalProvider.registerCircuit.main (finalInput 0 0 2 9 16)).1,
     (evaluate OrderedFinalProvider.ramCircuit.main (finalInput 0 32 33 9 16)).1,
     (evaluate OrderedFinalProvider.ramCircuit.main (finalInput 0 65537 65538 9 16)).1,
     (evaluate OrderedFinalProvider.ramCircuit.main (finalInput 0 65536 65538 9 16)).1] =
      [false, false, false, false, false, false] := by native_decide

/-- Both empty and physically permuted mixed final inventories close their private control bus. -/
theorem finalInventories :
    controlValid [finalVerifierRow, finalTerminalRow 0] &&
    controlValid [finalVerifierRow, finalRegisterRow 1 31, finalRegisterRow 0 0,
      controlRow OrderedFinalProvider.ramCircuit.main (finalInput 32 65536 65537 19 24)
        OrderedFinalProvider.channelName, finalTerminalRow 65537] = true := by native_decide

/-- Finalization cannot duplicate records or borrow initialization's fixed control boundary. -/
theorem rejectsMalformedFinalInventories :
    [controlValid [finalVerifierRow],
     controlValid [finalVerifierRow, finalTerminalRow 0, finalTerminalRow 0],
     controlValid [finalVerifierRow, finalRegisterRow 0 0, finalRegisterRow 0 0, finalTerminalRow 1],
     controlValid [finalVerifierRow, finalRegisterRow 0 0, finalRegisterRow 2 3, finalTerminalRow 1],
     controlValid [controlRow (OrderedBoundaryVerifier.circuit initChannel
       (Soundness.OrderedMemoryEnsemble.startKey (p := SP1Prime))
       Soundness.OrderedMemoryEnsemble.endKey).main () OrderedFinalProvider.channelName,
       finalTerminalRow 0]] = [false, false, false, false, false] := by native_decide

/-- Disabled invalid payloads remain physical Memory occurrences with zero multiplicity. -/
theorem paddingRetainsMemoryOccurrences :
    [controlRow initRegister.main ((registerInput 0 32 0).1, 0) "SP1Memory",
     controlRow initRam.main ((ramInput 0 32 0).1, 0) "SP1Memory",
     controlRow OrderedFinalProvider.registerCircuit.main
        ((finalInput 0 32 0 9 16).1, 0) "SP1Memory",
     controlRow OrderedFinalProvider.ramCircuit.main
        ((finalInput 0 32 0 9 16).1, 0) "SP1Memory"].all
      (fun row => row.1 && row.2.length == 1 && row.2.all (fun occurrence => occurrence.2 == 0)) = true := by
  native_decide

/-- Activity is constrained Boolean even when the payload could otherwise be padding. -/
theorem rejectsNonBooleanActivity :
    [(evaluate initRegister.main ((registerInput 0 0 1).1, 2)).1,
     (evaluate initRam.main ((ramInput 0 65536 65537).1, 2)).1,
     (evaluate OrderedFinalProvider.registerCircuit.main ((finalInput 0 0 1 9 16).1, 2)).1,
     (evaluate OrderedFinalProvider.ramCircuit.main ((finalInput 0 65536 65537 9 16).1, 2)).1] =
      [false, false, false, false] := by
  native_decide

/-- Initial/final physical Memory ledgers close only when every clock, location, and value agrees. -/
theorem pairedMemoryBoundary :
    let initial := controlRow initRam.main (ramInput 0 65536 65537) "SP1Memory"
    let final (value clock : ℕ) := controlRow OrderedFinalProvider.ramCircuit.main
      (finalInput 0 65536 65537 value clock) "SP1Memory"
    let value := (image.initialMemory.readWord 65536).toNat
    [controlValid [initial, final value 0], controlValid [initial, final (value + 1) 0],
      controlValid [initial, final value 8], controlValid [initial, final value 0, final value 0]] =
      [true, false, false, false] := by native_decide

private def finalMemoryFlags (program : Var Channels.MemoryMsg SP1Field → Circuit SP1Field (Var Channels.MemoryMsg SP1Field)) :
    List (SP1Field × Bool) :=
  let input := finalRecord 0 0 0
  let circuit := program (varFromOffset Channels.MemoryMsg 0)
  let env := (circuit.proverEnvironment (.empty _) (ProverHint.empty SP1Field) (toElements input).toList).toEnvironment
  ((FlatOperation.interactions (circuit.operations (size Channels.MemoryMsg)).toFlat).filter
    (fun interaction => interaction.channel.name == "SP1Memory")).map
      (fun interaction => (env interaction.mult, interaction.direction == .pull))

/-- Finalizers emit a unit Memory pull. Address-only proof views provide the separate
noncircular domain argument; the full-message ledger still rejects value and clock mismatches. -/
theorem finalizersUseUnitMemoryPulls :
    finalMemoryFlags FinalRegisterProvider.main = [(1, true)] ∧
      finalMemoryFlags FinalRamProvider.main = [(1, true)] := by native_decide

private def bootPublic : SP1PublicIO SP1Field where
  init_clk_0_16 := 1
  init_clk_16_24 := 0
  init_clk_24_32 := 0
  init_clk_32_48 := 0
  init_pc0 := 0
  init_pc1 := 1
  init_pc2 := 0
  final_clk_0_16 := 9
  final_clk_16_24 := 0
  final_clk_24_32 := 0
  final_clk_32_48 := 0
  final_pc0 := 4
  final_pc1 := 1
  final_pc2 := 0
  exit_code := 0
  is_execution_shard := 1
  committed_value_digest := Vector.replicate 32 0
  deferredProofsDigest := Vector.replicate 8 0
  commitSyscall := 0
  commitDeferredSyscall := 0

private def checkedVerifierRow (ledger : List (Interaction SP1Field)) (checkName name : String) :
    Bool × List (List SP1Field × SP1Field) :=
  let bytes := ledger.all fun interaction =>
    interaction.channel.name != "SP1Byte" || byteValid interaction.msg.toList
  let checks := ledger.filter fun interaction => interaction.channel.name == checkName
  let checked := decide (checks.length < SP1Prime) && checks.all fun interaction =>
    ((checks.filter (fun other => other.msg == interaction.msg)).map (·.signedMult)).sum == 0
  (bytes && checked, (ledger.filter (fun interaction => interaction.channel.name == name)).map
    (fun interaction => (interaction.msg.toList, interaction.signedMult)))

private def source : ExecutionSnapshot where
  sail := { registers := (configuredState 65536).regs, memory := image.initialMemory }
  host := {}
  clock := 17

private def localPublic : SP1PublicIO SP1Field :=
  { bootPublic with init_clk_0_16 := 17, final_clk_0_16 := 25 }

private def localVerifierLedger (snapshot : ExecutionSnapshot) (pi : SP1PublicIO SP1Field) :=
  let env := Environment.fromInput pi (.empty SP1Field)
  (Soundness.LocalCore.ensemble image snapshot).verifierOperations.interactions.map
    (AbstractInteraction.eval env)

private def localVerifierRow (snapshot : ExecutionSnapshot) (pi : SP1PublicIO SP1Field) :
    Bool × List (List SP1Field × SP1Field) :=
  checkedVerifierRow (localVerifierLedger snapshot pi)
    (Soundness.LocalCore.sourceChannel (p := SP1Prime) image snapshot).name
    Soundness.SnapshotMemoryEnsemble.channelName

/-- All eight checks survive installation, including zero-valued checks; the 61 committed
tables and the original 19 verifier occurrences remain intact. -/
theorem localVerifierInventory :
    (Soundness.LocalCore.ensemble (p := SP1Prime) image source).tables.length = 61 ∧
    (localVerifierLedger source localPublic).length = 35 ∧
    ((localVerifierLedger source localPublic).filter fun interaction => interaction.channel.name ==
      (Soundness.LocalCore.sourceChannel (p := SP1Prime) image source).name).length = 16 := by
  native_decide

/-- Nonzero-clock continuations and stopped identity segments pass the installed public checks.
A stopped source cannot advance the final clock. -/
theorem localVerifierStoppedClock :
    [(localVerifierRow source localPublic).1,
     (localVerifierRow { source with host.exitCode := some 0 }
       { localPublic with final_clk_0_16 := 17 }).1,
     (localVerifierRow { source with host.exitCode := some 0 } localPublic).1] =
      [true, true, false] := by native_decide

/-- Wrong PC/time, noncanonical clock limbs, unsupported platform mode, and corrupt source ROM
are rejected by the actual installed verifier, independently of the touched Memory inventory. -/
theorem localVerifierRejectsForgedSource :
    [(localVerifierRow source { localPublic with init_clk_0_16 := 18 }).1,
     (localVerifierRow source { localPublic with init_clk_24_32 := 1 }).1,
     (localVerifierRow source { localPublic with init_pc0 := 4 }).1,
     (localVerifierRow source { localPublic with init_pc1 := 0 }).1,
     (localVerifierRow source { localPublic with init_clk_0_16 := 65553, init_clk_16_24 := -1 }).1,
     (localVerifierRow { source with sail.registers := source.sail.registers.insert .misa 4100 }
       localPublic).1,
     (localVerifierRow { source with sail.memory := source.sail.memory.write 65536 0 } localPublic).1] =
      [false, false, false, false, false, false, false] := by native_decide

end SP1CleanTest.Core.MemoryBoundary
