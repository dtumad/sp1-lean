module

public import SP1Clean.Export.BoundaryPayloadHostCapacity
public import SP1Clean.Export.BoundaryPayloadCompiler

/-! # Native receiver heights from the genuine occurrence inventory -/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration Semantics Machine TraceGen FormalModel.Shard BoundaryPayload

/-- Grouping preserves each receipt exactly once when laying out the physical prefix table. -/
theorem parts_length (gs : List RetirementGroup) :
    (gs.flatMap RetirementGroup.parts).length = (gs.flatMap RetirementGroup.receipts).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,List.length_append,RetirementGroup.parts,compileParts_length,ih]

/-- Every contributing retirement has its own occurrence, even if its net change is zero. -/
theorem groups_le_receipts (gs : List RetirementGroup) (live : ∀ g ∈ gs, g.receipts ≠ []) :
    gs.length ≤ (gs.flatMap RetirementGroup.receipts).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have head := List.length_pos_iff.mpr (live _ List.mem_cons_self)
    have rest := ih (fun r m => live r (List.mem_cons_of_mem g m))
    simp only [List.flatMap_cons,List.length_cons,List.length_append]
    omega

/-- A valid accounting tape contains only retirements with genuine occurrences. -/
theorem tape_groups_nonempty {limit rank initial final : ℕ} {gs : List RetirementGroup}
    (valid : TapeValid limit rank initial final gs) : ∀ g ∈ gs, g.receipts ≠ [] := by
  induction gs generalizing rank initial with
  | nil => simp
  | cons x xs ih =>
    have head := valid.1.nonempty
    have tail := ih valid.2.2.2
    intro g m
    rcases List.mem_cons.mp m with rfl | rest
    · exact head
    · exact tail g rest

/-- The executable four-table allocation guard follows from geometry and the total
receipt count of the source permutation. -/
theorem receiver_fits {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (prior ctx)}
    (made : SparseTape.compileHintPeaks? ctx events = some w) (gs : List RetirementGroup)
    (total : (gs.flatMap RetirementGroup.receipts).length = (ramRecords ctx w).length + (hostRecords ctx w).length)
    (live : ∀ g ∈ gs, g.receipts ≠ []) : (receiverInputs ctx w gs).Fits := by
  obtain ⟨ram,host,both⟩ := compiled_source_counts execution preset made
  have groups := (groups_le_receipts gs live).trans_eq total
  have prefixCount := (parts_length gs).trans total
  have fits (n : ℕ) (small : n ≤ 2^24) : demandHeight n ≤ UInt64.size :=
    (demandHeight_le_pow small).trans (by decide : 2^24 ≤ UInt64.size)
  simp only [Inputs.Fits,receiverInputs,Inputs.parts,List.length_map,compileRetirements_length]
  exact ⟨fits _ (by omega),fits _ (by omega),fits _ (by omega),fits _ (by omega)⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
