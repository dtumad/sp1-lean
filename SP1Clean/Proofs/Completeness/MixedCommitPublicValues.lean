module

public import SP1Clean.Proofs.Chips.HostCommitChip.PublicValues
public import SP1Clean.Proofs.Completeness.MixedCommitLedger

/-! # Complete PublicValues inventories on the mixed commitment-bank tables -/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.CommitBanks
open Circuit Air.Flat Channels Machine HostCommitChip WitnessGeneration

/-- Each fixed lane emits all physical historical-value records at the generated row
activity, including the complete padding inventory. -/
theorem lane_public_ledger (deferred : Bool) (slot : Fin 8) (rows : List Entry) (data : ProverData SP1Field) (fit) :
    (laneTable deferred slot rows data fit).interactionsWith publicValuesChannel.toRaw =
      (guardedRows (lane slot rows)).flatMap (fun r => (publicMessages deferred slot r.1).map (publicValuesChannel.pushedIfValue r.2)) := by
  apply Table.ofInputs_ledger
  intro env
  simp only [Operations.interactionValuesWith,Component.interactionsWith_eq,Component.rowOperations]
  change (((circuit deferred slot).main (varFromOffset (F := SP1Field) RowInput 0)).operations (size RowInput)).interactionValuesWith publicValuesChannel.toRaw env = _
  rw [guarded_public,Guarded.eval_activity,eval_varFromOffset_valueFromOffset]
  have first : Eval.eval env (varFromOffset (F := SP1Field) RowInput 0).1 = (valueFromOffset RowInput 0 env).1 := by
    rw [← eval_varFromOffset_valueFromOffset]
    simp only [circuit_norm]
  rw [first]
  rfl

/-- Primary COMMIT uses five PublicValues sites per physical row. COMMIT_DEFERRED uses two. -/
theorem lane_public_occurrences (deferred : Bool) (slot : Fin 8) (rows : List Entry) (data : ProverData SP1Field) (fit) :
    ((laneTable deferred slot rows data fit).interactionsWith publicValuesChannel.toRaw).length =
      (if deferred then 2 else 5) * (guardedRows (F := SP1Field) (lane slot rows)).length := by
  rw [lane_public_ledger]
  induction guardedRows (F := SP1Field) (lane slot rows) with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    cases deferred <;> simp [publicMessages]

end SP1Clean.TraceGen.CommitBanks
