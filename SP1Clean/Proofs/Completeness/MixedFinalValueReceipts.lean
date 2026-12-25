module

public import SP1Clean.Proofs.Completeness.MixedTargetLedgers
import ToClean.Air.GuardedLedger

/-! # Matching the ordered finalizer to the target's full-record receipt

Both the finalizer and its target checker carry the same original clock, address and
word on every active occurrence. Disabled rows count at their physical padded height.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.MixedTargetMemory

open Circuit Air.Flat Semantics Machine Soundness Channels
open WriteProbe WriteProbe.SparseBoundary WitnessGeneration

private theorem received (ram : Bool) (env : Environment SP1Field) :
    let c := originalFinal (p := SP1Prime) ram
    c.operations.interactionValuesWith (FinalMemoryValue.channel ram).toRaw env =
      [(FinalMemoryValue.channel ram).pushedIfValue (c.rowInput env).2 (c.rowInput env).1.payload] := by
  intro c
  let p := if ram then OrderedFinalProvider.ramCircuit (p := SP1Prime) else OrderedFinalProvider.registerCircuit
  let v := varFromOffset (F := SP1Field) (OrderedMemoryProvider.RowInput MemoryMsg) 0
  let n := size (OrderedMemoryProvider.RowInput MemoryMsg)
  have off : (FinalMemoryValue.channel ram).toRaw ∉ p.channels := by
    intro used
    have found := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
    cases ram <;> contradiction
  have out : eval env (p.output v n) = (c.rowInput env).1.payload := finalRecordAt_eq ram env
  simp only [Operations.interactionValuesWith,Component.interactionsWith_eq,Component.rowOperations]
  change ((FinalMemoryReceipt.circuit ram p).main v |>.operations n).interactionValuesWith (FinalMemoryValue.channel ram).toRaw env = _
  rw [Operations.interactionValuesWith,FinalMemoryReceipt.receipt_interactions,
    InteractionRecovery.interactionsWith_main_eq_nil p.base _ _ _ off,List.nil_append,List.map_cons,List.map_nil,Channel.eval_pushedIf,out]
  change [_] = [(FinalMemoryValue.channel ram).pushedIfValue (valueFromOffset (OrderedMemoryProvider.RowInput MemoryMsg) 0 env).2 _]
  rw [← eval_varFromOffset_valueFromOffset,eval_pair]

/-- The ordered finalizer publishes one evaluated receipt for every physical padded row. -/
theorem final_receipts (ram : Bool) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field) (fit) :
    (finalTable ram ts data fit).interactionsWith (FinalMemoryValue.channel ram).toRaw =
      (guardedRows (F := SP1Field) (finalInputs ram 0 ts)).map (fun r => (FinalMemoryValue.channel ram).pushedIfValue r.2 r.1.payload) := by
  rw [List.map_eq_flatMap]
  exact Table.ofInputs_ledger (originalFinal ram) _ data ((guardedRows_length _).trans_le fit) (fun _ => trivial) _ _ (received ram)

/-- Generated final records and target checks cancel message by message at their full physical heights. -/
theorem final_values (s t : MemorySnapshot) (ram : Bool) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fit : demandHeight (ts.filter (fun r => r.ram == ram)).length ≤ UInt64.size) :
    let ht := demandHeight (ts.filter (fun r => r.ram == ram)).length
    let ledger := (finalTable ram ts data (by simpa only [finalInputs,orderedInputs_length] using fit)).interactionsWith (FinalMemoryValue.channel ram).toRaw ++
      (checkTable s t ram ts data fit).interactionsWith (FinalMemoryValue.channel ram).toRaw
    ledger.length = ht + ht ∧ LogUpBalanced ledger := by
  intro ht ledger
  let value := FinalMemoryValue.channel (p := SP1Prime) ram
  have checkSize := checkTable_sites s t ram ts data fit .value
  constructor
  · unfold ledger
    rw [List.length_append,final_receipts,List.length_map,guardedRows_length,finalInputs,orderedInputs_length]
    exact congrArg (_ + ·) checkSize
  · intro msg
    unfold ledger
    rw [balanceOf_append,final_receipts,guarded_push_sum,final_payloads]
    have check := checkTable_sum s t ram ts data fit .value msg
    change balanceOf ((checkTable s t ram ts data fit).interactionsWith value.toRaw) msg =
      balanceOf ((ts.filter (fun r => r.ram == ram)).map (fun r => value.pulledValue r.record)) msg at check
    rw [check]
    let records := (ts.filter (fun r => r.ram == ram)).map Terminal.record
    have paid := value.logUp_unit_of_perm (List.Perm.refl records) msg
    simpa only [balanceOf_append,records,List.map_map,Function.comp_def] using paid

end SP1Clean.TraceGen.MixedTargetMemory
