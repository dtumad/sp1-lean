module

public import SP1Clean.Proofs.Completeness.HintHandlerTransfers
public import SP1Clean.Soundness.HintWordChargeCount

/-! # Padded write bytes on the two physical HINT_READ transfer tables

The continuing and final tables share an activity column. Each real word writes eight
bytes even when part or all of the word is padding inside the *semantic* hint. Physical
table padding has a zero guard and never charges the execution.
-/

public section

open Clean

namespace SP1Clean.HintWordCharges

open Circuit Air.Flat Semantics TraceGen Soundness Machine FormalModel.Shard

/-- The actual generated cells count the selected word rows. Demand padding contributes zero. -/
theorem active_generated {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData SP1Field) (last : Bool) :
    active (HintHandlers.transferTable run last data).table =
      if last then (events.filterMap HintReadDemand.length?).length else HintReadDemand.continuing (events.filterMap HintReadDemand.length?) := by
  rw [← HintReadTransfers.selected_length run last]
  let entries := HintReadTransfers.history image source events
  let inputs := HintReadTransfers.physicalInputs last entries
  let c := HintReadCoverage.component (p := SP1Prime) last
  let own := c.inputData inputs data
  let build (i : HintReadWordChip.RowInput SP1Field) := c.buildRow i own (ProverHint.empty _)
  let flag := fun row : Array SP1Field => decide ((valueFromOffset HintReadWordChip.RowInput 0
    (Environment.fromArray row (ProverData.empty SP1Field))).2 = 1)
  change (inputs.map build).countP flag = _
  rw [List.countP_map]
  have same : inputs.countP (flag ∘ build) = inputs.countP (fun i => decide (i.2 = 1)) := by
    apply List.countP_congr
    intro row _
    have decoded := c.rowInput_buildRow row own (ProverData.empty SP1Field) (ProverHint.empty _)
    change valueFromOffset HintReadWordChip.RowInput 0 (Environment.fromArray (build row) (ProverData.empty SP1Field)) = row at decoded
    change decide ((valueFromOffset HintReadWordChip.RowInput 0 (Environment.fromArray (build row) (ProverData.empty SP1Field))).2 = 1) = true ↔ _
    rw [decoded]
  rw [same]
  unfold inputs HintReadTransfers.physicalInputs WitnessGeneration.demandRows
  rw [List.countP_append]
  have on (r : HintReadWordChip.RowInput SP1Field) (found : r ∈ HintReadTransfers.selected last entries) : r.2 = 1 := by
    obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp found
    exact HintReadTransfers.history_active run entry (List.mem_filter.mp mem).1
  have all : (HintReadTransfers.selected last entries).countP (fun r => decide (r.2 = 1)) = (HintReadTransfers.selected last entries).length :=
    List.countP_eq_length.mpr (fun i hi => decide_eq_true (on i hi))
  rw [all, List.countP_replicate]
  simp only [show (0 : HintReadWordChip.RowInput SP1Field).2 ≠ 1 from zero_ne_one, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero, entries]

/-- Generated physical word charges equal the release's semantic guest write usage. -/
theorem generated {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData SP1Field) :
    writeBytes (HintHandlers.transferTable run false data).table (HintHandlers.transferTable run true data).table =
      executionResources (policy SP1Prime image) image.program source.realize events .writeBytes := by
  simp only [writeBytes,active_generated,ite_false,ite_true,Bool.false_eq_true,HintReadDemand.writeBytes run.1.2]

end SP1Clean.HintWordCharges
