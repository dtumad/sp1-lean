module

meta import Clean.Circuit.WitnessExport
meta import SP1Clean.Proofs.Chips.HostHintLengthChip.Populate
meta import SP1Clean.Proofs.Chips.HostHintReadChip.Populate
meta import SP1Clean.Soundness.HostHintReadHandoff
meta import SP1CleanTest.Core.HintReadFixtures
import SP1Clean.Proofs.Chips.HostCallChip.Ledger
import SP1Clean.Proofs.Chips.HostCallChip.Formal
public import SP1Clean.Math.SP1Field
public import Clean.Circuit.WitnessExport
public import SP1Clean.Soundness.HostHintReadHandoff
import SP1Clean.Proofs.Chips.HostHintReadChip.Populate
import SP1Clean.Proofs.Chips.HostHintLengthChip.Populate
public import SP1CleanTest.Core.HintReadFixtures
import ToClean.Air.TableBuild
import Mathlib.Tactic.IntervalCases

/-! # Executed instruction-to-host handoff regressions

Run complete syscall rows through the witness program, all assertions,
and Byte/Memory/Program local checks. State, Exit and PublicValues balance, and the host effects,
remain whole-ensemble obligations outside these local satisfiability tests.
-/

public section

open Clean hiding Table

namespace SP1CleanTest.Core.HostCall

open Circuit Air.Flat SP1Clean SP1Clean.SyscallInstrsChip SP1Clean.Semantics

private instance byteDecidable (op : ByteOpcode) (a b c : SP1Field) : Decidable (op.constrain a b c) := by
  cases op <;> unfold ByteOpcode.constrain <;> infer_instance

private def byteValid (values : List SP1Field) : Bool :=
  match values with
  | [opcode, a, b, c] =>
    [ByteOpcode.AND, .OR, .XOR, .U8Range, .LTU, .MSB, .Range].any fun op =>
      opcode == (op.idx : SP1Field) && decide (op.constrain a b c)
  | _ => false

private def memoryValid (values : List SP1Field) : Bool :=
  match values with
  | [_, low, _, _, _, a, b, c, d] =>
    low.val < 2 ^ 24 && [a, b, c, d].all (fun limb => limb.val < 65536)
  | _ => false

def evaluate (input : Inputs SP1Field) :
    Bool × List (String × List SP1Field × SP1Field) :=
  let program := HostCallChip.main (varFromOffset Inputs 0)
  let env := (program.proverEnvironment (.empty _) (ProverHint.empty SP1Field) (toElements input).toList).toEnvironment
  let operations := (program.operations (size Inputs)).toFlat
  let valid := operations.all fun operation =>
    match operation with
    | .assert expression => env expression == 0
    | .lookup _ => false
    | .witness .. => true
    | .interact interaction =>
      if env interaction.mult == 0 then true
      else if interaction.channel.name == "SP1Byte" then byteValid (interaction.msg.map env).toList
      else if interaction.channel.name == "SP1Memory" then memoryValid (interaction.msg.map env).toList
      else if interaction.channel.name == "SP1Program" then
        (interaction.msg.map env).toList == [0, 1, 0, 50, 5, 10, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0]
      else ["SP1State", "SP1Exit", "SP1Syscall", "SP1PublicValues", "sp1.native.host_call"].contains
        interaction.channel.name
  (valid, (FlatOperation.interactions operations).filterMap fun interaction =>
    if env interaction.mult == 0 then none else
      some (interaction.channel.name, (interaction.msg.map env).toList, (interaction.eval env).signedMult))

def row (code : ℕ) : Inputs SP1Field :=
  { state := ⟨0, 0, 1, #v[0, 1, 0]⟩
    op_a := 5, op_a_memory := ⟨#v[code, 0, 0, 0], ⟨0, 4⟩⟩, op_a_0 := 0
    op_b := 10, op_b_memory := ⟨#v[0, 0, 0, 0], ⟨0, 3⟩⟩
    op_c := 11, op_c_memory := ⟨#v[0, 0, 0, 0], ⟨0, 2⟩⟩
    next_pc := if code == 0 then #v[1, 0, 0] else #v[4, 1, 0]
    is_halt := if code == 0 then 1 else 0
    op_a_value := if code == 3 then #v[0, 0, 0, 0] else #v[code, 0, 0, 0]
    syscall_id_bytes := ⟨#v[code, 0, 0, 0]⟩
    is_enter_unconstrained := IsZeroOperation.populate ((code : SP1Field) - 3)
    is_hint_len := IsZeroOperation.populate ((code : SP1Field) - 240)
    is_halt_zero := IsZeroOperation.populate (code : SP1Field)
    is_commit := IsZeroOperation.populate ((code : SP1Field) - 16)
    is_commit_deferred := IsZeroOperation.populate ((code : SP1Field) - 26)
    digest_index_bits := if code == 16 || code == 26 then #v[1, 0, 0, 0, 0, 0, 0, 0] else 0
    digest_word := 0, op_b_cmp := ⟨1⟩, op_c_cmp := ⟨1⟩, is_real := 1 }

/-- Every native code has a satisfying complete instruction-to-host row. -/
theorem supportedCalls : [0, 2, 3, 16, 26, 27, 240, 241].all
    (fun code => (evaluate (row code)).1) = true := by native_decide

/-- WRITE issues one native event and has exactly the released x11, x10 and x5 accesses. -/
theorem writeLedger : ((evaluate (row 2)).2.filter fun item =>
    item.1 == "sp1.native.host_call" ||
      (item.1 == "SP1Memory" && item.2.1[2]? == some 12)) =
    [("sp1.native.host_call", [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], 1)] := by
  native_decide

/-- Every active caller publishes its complete common event and six signed Memory edges. -/
theorem callLedgers : [0, 2, 3, 16, 26, 27, 240, 241].all (fun code =>
    let ledger := (evaluate (row code)).2
    (ledger.filter (fun item => item.1 == "SP1Memory")).length == 6 &&
    (ledger.filter (fun item => item.1 == "sp1.native.host_call")).map (fun item => item.2) ==
      [((toElements (HostCallChip.message (row code))).toList, 1)]) = true := by native_decide

/-- Padding satisfies the checker and emits no active handoff or Memory transition. -/
theorem padding :
    let input := { (row 2) with is_real := 0 }
    (evaluate input).1 = true ∧ (evaluate input).2 = [] := by native_decide

/-- All four code limbs feed the native profile check, including its high bits. -/
theorem rejectedAliases :
    [#v[2, 0, 1, 0], #v[2, 0, 0, 1], #v[2, 1, 0, 0], #v[4, 0, 0, 0]].all (fun code =>
      !(evaluate { (row 2) with op_a_memory := ⟨code, ⟨0, 4⟩⟩ }).1) = true := by native_decide

/-- info: exportable ✓ (6 witness cells) -/
#guard_msgs in
#assert_exportable (HostCallChip.circuit (p := SP1Prime))

def hintHandler (clock : ℕ) : HostHintReadChip.Inputs SP1Field :=
  let host : HostState := { io := ⟨[[]], []⟩ }
  let context : HostReadContext :=
    ⟨fun index => if index == 5 then some 241
      else if index == 10 then some 65536 else if index == 11 then some 0 else none, fun _ => none⟩
  let executed := (host.run ⟨{ readOnly := fun _ => false }, SP1Prime⟩ context).getD
    ⟨.hintRead, 0, 0, 0, ⟨host, none⟩⟩
  HostHintReadChip.populate (HintQueue.ofList [[]]).1 1 0 clock executed

def instructionOfCall (message : HostCallChip.Message SP1Field) : Inputs SP1Field :=
  let base := row message.code[0].val
  { base with
      state := { base.state with
        clk_high := message.clk_high
        clk_0_16 := (message.clk_low.val % 65536 : ℕ)
        clk_16_24 := (message.clk_low.val / 65536 : ℕ) }
      op_a_memory := ⟨message.code, ⟨0, message.clk_low + 3⟩⟩
      op_b_memory := ⟨message.arg1, ⟨0, message.clk_low + 2⟩⟩
      op_c_memory := ⟨message.arg2, ⟨0, message.clk_low + 1⟩⟩
      op_a_value := message.result }

private def tableOf (component : Component SP1Field) (inputs : List (component.Input SP1Field))
    (bounded : inputs.length ≤ UInt64.size)
    (fixed : component.FixedRowsMatch (inputs.map (component.buildRow ·
      (component.inputData inputs (ProverData.empty SP1Field)) (ProverHint.empty SP1Field))) := by trivial) : Table SP1Field :=
  Table.build component inputs (component.inputData inputs (ProverData.empty SP1Field)) (ProverHint.empty SP1Field)
    bounded fixed (component.inputData_consistent inputs (ProverData.empty SP1Field))

def instructionTable (rows : List (Inputs SP1Field))
    (bounded : rows.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map, List.length_append, List.length_reverse]; decide) : Table SP1Field :=
  tableOf Soundness.HostCallLedger.producer rows bounded

private def handlerTable (rows : List (HostHintReadChip.Inputs SP1Field))
    (bounded : rows.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map, List.length_append, List.length_reverse]; decide) : Table SP1Field :=
  tableOf Soundness.HostHintReadCoverage.handler (rows.map fun row => (row, (1 : SP1Field))) ((List.length_map (f := fun row : HostHintReadChip.Inputs SP1Field => (row, (1 : SP1Field)))).le.trans bounded)

def handoff (instructions : List (Inputs SP1Field)) (handlers : List (HostHintReadChip.Inputs SP1Field))
    (instructionBound : instructions.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map, List.length_append, List.length_reverse]; decide)
    (handlerBound : handlers.length ≤ UInt64.size := by simp only [List.length_cons, List.length_nil, List.length_map, List.length_append, List.length_reverse]; decide) : Bool :=
  let tables := [instructionTable instructions instructionBound, handlerTable handlers handlerBound]
  let data := deriveProverData tables #[]
  let ledger := tables.flatMap fun table =>
    table.table.flatMap fun physical =>
      let env := Environment.fromArray physical data
      (FlatOperation.interactions table.component.rowOperations.toFlat).filterMap fun interaction =>
        if interaction.channel.name == "sp1.native.host_call" then
          some (interaction.channel.name, (interaction.msg.map env).toList, (interaction.eval env).signedMult) else none
  HintReadFixtures.balanced ledger

/-- Physical decoding and the full handoff retain two clock epochs and discard only padding.
The instruction rows also pass the existing assertion, lookup, and local-channel checker. -/
theorem physicalHandoff :
    let handlers := [hintHandler 1, hintHandler (2 ^ 24 + 1)]
    let instructions := handlers.map fun handler => instructionOfCall handler.call
    let padding := { (row 2) with is_real := 0 }
    instructions.all (fun input => (evaluate input).1) = true ∧
      handoff (padding :: instructions ++ [padding]) handlers.reverse = true ∧
      ((Soundness.HostCallLedger.calls (instructionTable (padding :: instructions ++ [padding]))
        (deriveProverData [instructionTable (padding :: instructions ++ [padding])] #[])).map
        Soundness.HostCallLedger.clock) = [(0, 1), (1, 1)] := by native_decide

/-- An extra handler or a changed full return word cannot balance one instruction.
Duplicating both sides still balances, showing why CPU event uniqueness is essential. -/
theorem duplicateAndForgedHandoff :
    let handler := hintHandler 1
    let instruction := instructionOfCall handler.call
    handoff [instruction] [] = false ∧
      handoff [instruction] [handler, handler] = false ∧
      handoff [instruction] [{ handler with call := { handler.call with result := #v[241, 0, 0, 1] } }] = false ∧
      handoff [instruction, instruction] [handler, handler] = true ∧
      decide (((Soundness.HostCallLedger.calls (instructionTable [instruction, instruction])
        (deriveProverData [instructionTable [instruction, instruction]] #[])).map
        Soundness.HostCallLedger.clock).Nodup) = false := by native_decide

def installed : Table SP1Field :=
  let image : ProgramImage := ⟨[(65536, 0x73)], 65536, []⟩
  let source : ExecutionSnapshot :=
    { sail := { registers := (Semantics.configuredState 65536).regs, memory := image.initialMemory }
      host := {}, clock := 1 }
  let padding := { (row 2) with is_real := 0 }
  (instructionTable [padding, row 2, padding]).withComponent
    ((Soundness.HostLocalCore.tables image source [Soundness.HostHintReadCoverage.handler])[58]'(by
      rw [Soundness.HostLocalCore.tables_length]; decide)) rfl rfl

def physicalLedger (table : Table SP1Field) (name : String) : List (String × List SP1Field × SP1Field) :=
  table.table.flatMap fun physical =>
    let env := Environment.fromArray physical (deriveProverData [table] #[])
    (FlatOperation.interactions table.component.rowOperations.toFlat).filterMap fun interaction =>
      if interaction.channel.name == name && env interaction.mult != 0 then
        some (name, (interaction.msg.map env).toList, (interaction.eval env).signedMult) else none

def physicalChecks (table : Table SP1Field) : Bool :=
  table.table.all fun physical =>
    let env := Environment.fromArray physical (deriveProverData [table] #[])
    table.component.rowOperations.toFlat.all fun operation =>
      match operation with
      | .assert expression => env expression == 0
      | .lookup _ => false
      | .witness .. | .interact .. => true

/-- The installed WRITE row and its padding preserve the released instruction cells, constraints,
State edge and complete active Memory ledger against the same closing frontier. -/
theorem installedMemoryProjection :
    let projected := installed.projectPrefix SyscallInstrsChip.component (by decide) (by rfl)
    let originalMemory := physicalLedger projected "SP1Memory"
    let memory := physicalLedger installed "SP1Memory"
    let frontier := originalMemory.map (fun item => (item.1, item.2.1, - item.2.2))
    physicalChecks installed = true ∧ physicalChecks projected = true ∧
      projected.table = installed.table.map (·.extract 0 (SyscallInstrsChip.component (p := SP1Prime)).width) ∧
      physicalLedger projected "SP1State" = physicalLedger installed "SP1State" ∧
      (physicalLedger installed "SP1State").length = 2 ∧
      memory = originalMemory ∧ originalMemory.length = 6 ∧
      HintReadFixtures.balanced (memory ++ frontier) = true ∧
      HintReadFixtures.balanced (originalMemory ++ frontier) = true := by native_decide

def lengthHandler : HostHintLengthChip.Inputs SP1Field :=
  let host : HostState := { io := ⟨[[1, 2, 3]], []⟩ }
  let context : HostReadContext := ⟨fun index => if index == 5 then some 240 else some 0, fun _ => none⟩
  let executed := (host.run ⟨{ readOnly := fun _ => false }, SP1Prime⟩ context).getD
    ⟨.hintLength, 0, 0, 0, ⟨host, none⟩⟩
  HostHintLengthChip.populate (HintQueue.ofList [[1, 2, 3]]).1 1 0 (2 ^ 24 + 1) executed

def enterMessage : HostCallChip.Message SP1Field :=
  HostControl.message 17 ⟨.enterUnconstrained, 0, 0, 0, ⟨{}, none⟩⟩

/-- Physical tables in the real 21-handler registry order, with three different active kinds. -/
def registeredTables : List (Table SP1Field) :=
  let views := Soundness.HostHintReadHandoff.registeredReceivers (p := SP1Prime)
  List.ofFn fun index : Fin views.length =>
    if index.val = 0 then handlerTable [hintHandler 1]
    else if index.val = 2 then tableOf (Soundness.HostCallReceivers.profileNoop (p := SP1Prime) true).component
      [(enterMessage, 1)] (by exact (show 1 ≤ UInt64.size from by decide))
    else if index.val = 19 then tableOf (Soundness.HostCallReceivers.hintLength (p := SP1Prime) false).component
      [(lengthHandler, 1)] (by exact (show 1 ≤ UInt64.size from by decide))
    else tableOf views[index].component [] (by exact Nat.zero_le _) (by
      fin_cases index <;> trivial)

/-- The heterogeneous physical tables retain the exact registered components, without casts. -/
private theorem registeredTables_components :
    registeredTables.map (·.component) =
      (Soundness.HostHintReadHandoff.registeredReceivers (p := SP1Prime)).map (·.component) := by
  apply List.ext_getElem
  · simp only [registeredTables, List.length_map, List.length_ofFn]
  intro index bound otherBound
  have small : index < 21 := otherBound
  interval_cases index <;> rfl

/-- The actual heterogeneous registry reads every full call and balances reversed instructions
with padding. Removing or duplicating a handler fails the physical ledger. This is a handoff
regression; it does not claim that all the other channels form a complete execution witness. -/
theorem registeredReceiverHandoff :
    let views := Soundness.HostHintReadHandoff.registeredReceivers (p := SP1Prime)
    let messages := [(hintHandler 1).call, enterMessage, lengthHandler.call]
    let padding := { (row 2) with is_real := 0 }
    let instructions := instructionTable (padding :: (messages.map instructionOfCall).reverse ++ [padding])
    let ledger := registeredTables.flatMap fun table => physicalLedger table "sp1.native.host_call"
    views.length = 21 ∧ registeredTables.all physicalChecks = true ∧ physicalChecks instructions = true ∧
      (ReceiverView.messages views registeredTables).map toElements = messages.map toElements ∧
      HintReadFixtures.balanced (physicalLedger instructions "sp1.native.host_call" ++ ledger) = true ∧
      HintReadFixtures.balanced (physicalLedger instructions "sp1.native.host_call" ++ ledger.drop 1) = false ∧
      HintReadFixtures.balanced (physicalLedger instructions "sp1.native.host_call" ++ ledger ++ ledger.take 1) = false := by
  native_decide

end SP1CleanTest.Core.HostCall
