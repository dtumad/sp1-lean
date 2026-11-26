import SP1Clean.Proofs.Completeness.HintHandlerTransfers

/-! # Padded write bytes on the two physical HINT_READ transfer tables

The continuing and final tables share an activity column. Each real word writes eight
bytes even when part or all of the word is padding inside the *semantic* hint. Physical
table padding has a zero guard and never charges the execution.
-/

namespace SP1Clean.HintWordCharges

open Circuit Air.Flat Semantics TraceGen Soundness Machine FormalModel.Shard

private abbrev F := ZMod SP1Prime

/-- Decode the transfer activity from exactly the committed input cells. -/
def active (rows : List (Array F)) : ℕ :=
  rows.countP fun row => decide ((valueFromOffset HintReadWordChip.RowInput 0
    (Environment.fromArray row (ProverData.empty F))).2 = 1)

/-- Eight bytes per enabled transfer in either of the two physical components. -/
def writeBytes (continuing final : List (Array F)) : ℕ := 8 * (active continuing + active final)

/-- The actual generated cells count the selected word rows. Demand padding contributes zero. -/
theorem active_generated {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData F) (last : Bool) :
    active (HintHandlers.transferTable run last data).table =
      if last then (events.filterMap HintReadDemand.length?).length else HintReadDemand.continuing (events.filterMap HintReadDemand.length?) := by
  rw [← HintReadTransfers.selected_length run last]
  let entries := HintReadTransfers.history image source events
  let inputs := HintReadTransfers.physicalInputs last entries
  let c := HintReadCoverage.component (p := SP1Prime) last
  let own := c.inputData inputs data
  let build (i : HintReadWordChip.RowInput F) := c.buildRow i own (ProverHint.empty _)
  let flag := fun row : Array F => decide ((valueFromOffset HintReadWordChip.RowInput 0
    (Environment.fromArray row (ProverData.empty F))).2 = 1)
  change (inputs.map build).countP flag = _
  rw [List.countP_map]
  have same : inputs.countP (flag ∘ build) = inputs.countP (fun i => decide (i.2 = 1)) := by
    apply List.countP_congr
    intro row _
    have decoded := c.rowInput_buildRow row own (ProverData.empty F) (ProverHint.empty _)
    change valueFromOffset HintReadWordChip.RowInput 0 (Environment.fromArray (build row) (ProverData.empty F)) = row at decoded
    change decide ((valueFromOffset HintReadWordChip.RowInput 0 (Environment.fromArray (build row) (ProverData.empty F))).2 = 1) = true ↔ _
    rw [decoded]
  rw [same]
  unfold inputs HintReadTransfers.physicalInputs
  rw [List.countP_append]
  have on (r : HintReadWordChip.RowInput F) (found : r ∈ HintReadTransfers.selected last entries) : r.2 = 1 := by
    obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp found
    exact HintReadTransfers.history_active run entry (List.mem_filter.mp mem).1
  have all : (HintReadTransfers.selected last entries).countP (fun r => decide (r.2 = 1)) = (HintReadTransfers.selected last entries).length :=
    List.countP_eq_length.mpr (fun i hi => decide_eq_true (on i hi))
  rw [all, List.countP_replicate]
  simp only [show (0 : HintReadWordChip.RowInput F).2 ≠ 1 from zero_ne_one, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero, entries]

/-- Generated physical word charges equal the release's semantic guest write usage. -/
theorem generated {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) (data : ProverData F) :
    writeBytes (HintHandlers.transferTable run false data).table (HintHandlers.transferTable run true data).table =
      executionResources (policy SP1Prime image) image.program source.realize events .writeBytes := by
  simp only [writeBytes,active_generated,ite_false,ite_true,Bool.false_eq_true,HintReadDemand.writeBytes run.1.2]

end SP1Clean.HintWordCharges
