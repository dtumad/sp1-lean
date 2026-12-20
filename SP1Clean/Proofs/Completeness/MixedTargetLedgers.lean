module

public import SP1Clean.Proofs.Completeness.MixedTargetChecks
import SP1Clean.Proofs.Completeness.MixedSnapshotChanges
import ToClean.Air.GuardedLedger

/-! # Evaluated final-value and change occurrences of the two target checkers

Every physical register or RAM row consumes its full clocked value. On the change
channel its coefficient additionally tests whether the two snapshot words differ.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.MixedTargetMemory

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Channels
open WriteProbe.SparseBoundary WitnessGeneration

/-- Two independent records on a target checker row. -/
inductive EndpointMessage where
  | value | change

namespace EndpointMessage

/-- The full final value is specific to the address space. Both address spaces share
one private tagged-change channel. -/
@[expose] def channel (ram : Bool) : EndpointMessage → RawChannel SP1Field
  | .value => (FinalMemoryValue.channel ram).toRaw
  | .change => FinalMemoryChange.channel.toRaw

/-- A padded row has zero weight on both protocols. An active restored word contributes
a receipt while its change coefficient is zero. -/
@[expose] def emit (ram : Bool) (a : SP1Field) (r : FinalMemoryChange.Inputs SP1Field) : EndpointMessage → Interaction SP1Field
  | .value => (FinalMemoryValue.channel ram).pulledIfValue a r.record
  | .change => FinalMemoryChange.channel.pushedIfValue (a * r.selected) (FinalMemoryChange.key ram r.record)

end EndpointMessage

private theorem registerRow (s : MemorySnapshot) (env : Environment SP1Field) (k : EndpointMessage) :
    let c := checkComponent s false
    c.operations.interactionValuesWith (k.channel false) env =
      [k.emit false (c.rowInput env).2 (checkFields false (c.rowInput env).1)] := by
  intro c
  simp only [Operations.interactionValuesWith,Component.interactionsWith_eq,Component.rowOperations]
  change (((FinalRegisterCheck.circuit s).main (varFromOffset FinalRegisterCheck.RowInput 0)).operations
    (size FinalRegisterCheck.RowInput)).interactionValuesWith (k.channel false) env = _
  let row := valueFromOffset FinalRegisterCheck.RowInput 0 env
  change _ = [k.emit false row.2 ⟨row.1.record,row.1.selected⟩]
  cases k
  · rw [EndpointMessage.channel,FinalRegisterCheck.guarded_receipt_values]
    simp only [EndpointMessage.emit,row,← eval_varFromOffset_valueFromOffset,circuit_norm]
  · rw [EndpointMessage.channel,FinalRegisterCheck.guarded_change_values]
    simp only [EndpointMessage.emit,row,← eval_varFromOffset_valueFromOffset,circuit_norm]

private theorem ramRow (s : MemorySnapshot) (env : Environment SP1Field) (k : EndpointMessage) :
    let c := checkComponent s true
    c.operations.interactionValuesWith (k.channel true) env =
      [k.emit true (c.rowInput env).2 (checkFields true (c.rowInput env).1)] := by
  intro c
  simp only [Operations.interactionValuesWith,Component.interactionsWith_eq,Component.rowOperations]
  change (((FinalRamCheck.circuit s).main (varFromOffset FinalRamCheck.RowInput 0)).operations
    (size FinalRamCheck.RowInput)).interactionValuesWith (k.channel true) env = _
  let row := valueFromOffset FinalRamCheck.RowInput 0 env
  change _ = [k.emit true row.2 ⟨row.1.record,row.1.selected⟩]
  cases k
  · rw [EndpointMessage.channel,FinalRamCheck.guarded_receipt_values]
    simp only [EndpointMessage.emit,row,← eval_varFromOffset_valueFromOffset,circuit_norm]
  · rw [EndpointMessage.channel,FinalRamCheck.guarded_change_values]
    simp only [EndpointMessage.emit,row,← eval_varFromOffset_valueFromOffset,circuit_norm]

/-- Literal interactions of either target checker on a final receipt or change channel. -/
theorem checkTable_ledger (s t : MemorySnapshot) (ram : Bool) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fit) (k : EndpointMessage) :
    (checkTable s t ram ts data fit).interactionsWith (k.channel ram) =
      (guardedRows (F := SP1Field) (checkerInputs s t ram ts)).map (fun r => k.emit ram r.2 (checkFields ram r.1)) := by
  rw [List.map_eq_flatMap]
  cases ram
  · exact Table.ofInputs_ledger (checkComponent t false) _ data _ (fun _ => trivial) _ _ (fun env => registerRow t env k)
  · exact Table.ofInputs_ledger (checkComponent t true) _ data _ (fun _ => trivial) _ _ (fun env => ramRow t env k)

/-- Each actual (possibly disabled) checker row contributes exactly one site on each protocol. -/
theorem checkTable_sites (s t : MemorySnapshot) (ram : Bool) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fit) (k : EndpointMessage) :
    ((checkTable s t ram ts data fit).interactionsWith (k.channel ram)).length =
      demandHeight (ts.filter (fun r => r.ram == ram)).length := by
  rw [checkTable_ledger,List.length_map,guardedRows_length]
  have projected := congrArg List.length (checkerInputs_fields s t ram ts)
  simpa only [List.length_map] using congrArg demandHeight projected

/-- The signed raw ledger at any message equals the sum of the unpadded terminal records. -/
theorem checkTable_sum (s t : MemorySnapshot) (ram : Bool) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fit) (k : EndpointMessage) (msg : Array SP1Field) :
    balanceOf ((checkTable s t ram ts data fit).interactionsWith (k.channel ram)) msg =
      balanceOf ((ts.filter (fun r => r.ram == ram)).map (fun r =>
        k.emit ram 1 ⟨r.record,if MemoryMsg.locOf r.record ∈ s.changes t then 1 else 0⟩)) msg := by
  rw [checkTable_ledger,List.map_eq_flatMap]
  let emit (r : Payload ram SP1Field × SP1Field) := [k.emit ram r.2 (checkFields ram r.1)]
  have padding : balanceOf (emit (0,0)) msg = 0 := by
    rw [balanceOf_cons]
    cases k <;> simp [EndpointMessage.emit,balanceOf,Channel.pulledIfValue,Channel.pushedIfValue,Interaction.signedMult]
  rw [guardedRows_balanceOf (checkerInputs s t ram ts) emit msg padding]
  have same := congrArg (List.map (fun r => k.emit ram 1 r)) (checkerInputs_fields s t ram ts)
  simp only [List.map_map,Function.comp_def] at same
  change balanceOf ((checkerInputs s t ram ts).flatMap (fun r => [k.emit ram 1 (checkFields ram r)])) msg = _
  rw [← List.map_eq_flatMap,same]

end SP1Clean.TraceGen.MixedTargetMemory
