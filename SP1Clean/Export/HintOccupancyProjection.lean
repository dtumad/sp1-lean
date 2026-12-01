import SP1Clean.Export.HintOccupancyInstallation
import SP1Clean.Export.SpatialAllocationCompleteness

/-! # Projecting the suffix-checked verifier onto its original native witness

Only the allocation source gains a ticket. The two appended tables are silent on
all original protocols. Thus removing them and restoring the allocation component
preserves the canonical public header and each earlier signed occurrence.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics HintNodeOccupancy
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.withAllocationLimit

theorem old_distinct (ch : RawChannel F) (mem : ch ∈ (prior ctx).channels) : ch ≠ nodeTicket.toRaw ∧ ch ≠ channel.toRaw := by
  have listed := List.mem_map_of_mem (f := RawChannel.name) mem
  constructor <;> rintro rfl
  · exact (channel_names_fresh ctx).1 listed
  · exact (channel_names_fresh ctx).2 listed

/-- Compare the row layouts before and after marking the allocator. -/
theorem preserved : Ensemble.SameRows (fun ch => ch ≠ nodeTicket.toRaw) (prior ctx) (marked ctx) := by
  apply Ensemble.SameRows.ofDecoration _ (prior ctx) (marked ctx) (List.length_set ..) rfl
  intro i
  let slot := allocator ctx
  let new := AllocationSource.component (p := SP1Prime)
  have inSet : i.val < ((prior ctx).tables.set slot.index.val new).length := by simpa only [List.length_set] using i.isLt
  change Component.SameRows _ (prior ctx).tables[i.val] (((prior ctx).tables.set slot.index.val new)[i.val]'inSet)
  rw [List.getElem_set inSet]
  split
  next here =>
    have same : i = slot.index := Fin.ext here.symm
    subst i
    rw [slot.component_eq]
    exact AllocationSource.sameRows.symm
  next => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem prior_free : LookupFree (prior ctx).tables := by
  unfold prior HostResources.withAllocationLimit
  exact (HostResources.host_lookupFree ctx).set (HostHintSnapshot.Seal.Allocations.lookups ..) _

theorem lookupFree : LookupFree (assembly ctx).tables := by
  rw [(appended ctx).tables]
  apply ((preserved ctx).lookupFree (prior_free ctx)).append
  apply LookupFree.cons _ (LookupFree.cons _ LookupFree.nil)
  · rw [Component.lookups_eq]
    rfl
  · apply Component.lookups_eq_nil_of_main
    intro input offset
    exact Guarded.main_lookups (stepCircuit ctx.limits) (stepSupported ctx.limits) input offset

theorem extra_silent (ch : RawChannel F) (mem : ch ∈ (prior ctx).channels) : ∀ t ∈ extra ctx, ch ∉ t.circuit.channels := by
  obtain ⟨ticket,occ⟩ := old_distinct ctx ch mem
  intro t added
  rcases List.mem_cons.mp added with rfl | last
  · change ch ∉ [channel.toRaw]
    simpa only [List.mem_singleton] using occ
  · obtain rfl := List.mem_singleton.mp last
    change ch ∉ [nodeTicket.toRaw,channel.toRaw] ++ [nodeTicket.toRaw,channel.toRaw]
    simp [ticket,occ]

/-- Erase the two appended tables and the mandatory ticket without rewriting the original cells. -/
def project (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (prior ctx) :=
  (preserved ctx).transport ((appended ctx).project w)

theorem project_header (w : EnsembleWitness (assembly ctx)) : (project ctx w).publicInput = w.publicInput :=
  ((preserved ctx).publicInput _).trans ((appended ctx).publicInput w)

theorem project_ledger (w : EnsembleWitness (assembly ctx)) (ch : RawChannel F) (old : ch ∈ (prior ctx).channels) :
    (project ctx w).interactionsWith ch = w.interactionsWith ch := by
  rw [project,(preserved ctx).ledger _ ch (old_distinct ctx ch old).1]
  exact ((appended ctx).ledger_of_silent w ch (extra_silent ctx ch old)).symm

theorem project_valid (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (project ctx w).Constraints ∧ (project ctx w).InteractionsFit .logUp ∧ (project ctx w).Balanced .logUp := by
  refine ⟨(preserved ctx).constraints _ ((appended ctx).constraints w ((preserved ctx).lookupFree (prior_free ctx)) checked),?_,?_⟩
  · intro ch old
    rw [project_ledger ctx w ch old]
    exact fit ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))
  · intro ch old
    rw [project_ledger ctx w ch old]
    exact raw ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))

/-- The same 114th indexed physical role after registration and decoration. -/
def markedAllocator : TableSlot (marked ctx).tables AllocationSource.component :=
  ⟨⟨(allocator ctx).index.val,by change _ < ((prior ctx).tables.set (allocator ctx).index.val AllocationSource.component).length; rw [List.length_set]; exact (allocator ctx).index.isLt⟩,List.getElem_set_self _⟩

private theorem verifier_silent (ch : RawChannel F) (fresh : ∀ c ∈ (prior ctx).channels, c ≠ ch)
    (w : EnsembleWitness (marked ctx)) : w.verifierInteractionsWith ch = [] := by
  have quiet : (prior ctx).verifierOperations.interactionsWith ch = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i mem
    change i ∈ (prior ctx).verifier.operations.circuitOperations.interactions at mem
    rw [Verifier.Operations.circuitOperations_interactions] at mem
    simpa using fresh i.channel ((prior ctx).verifier_channels (Verifier.Operations.channel_mem_of_mem_interactions mem))
  exact congrArg (List.map (AbstractInteraction.eval w.data.publicEnvironment)) quiet

theorem ticket_only (w : EnsembleWitness (marked ctx)) :
    w.interactionsWith nodeTicket.toRaw = ((markedAllocator ctx).table w).interactionsWith nodeTicket.toRaw := by
  apply (markedAllocator ctx).sole_ledger w _ (verifier_silent ctx _ (fun c m => (old_distinct ctx c m).1) w)
  intro j other
  let slot := allocator ctx
  change j.val ≠ slot.index.val at other
  change nodeTicket.toRaw ∉ ((prior ctx).tables.set slot.index.val AllocationSource.component)[j.val].circuit.channels
  rw [List.getElem_set_ne (Ne.symm other) _]
  intro used
  exact (old_distinct ctx _ ((prior ctx).tables_channels _ (List.getElem_mem _) used)).1 rfl

theorem no_prior_occupancies (w : EnsembleWitness (marked ctx)) : w.interactionsWith channel.toRaw = [] := by
  have verifier := verifier_silent ctx _ (fun c m => (old_distinct ctx c m).2) w
  change w.verifierInteractionsWith channel.toRaw ++ w.tables.flatMap _ = []
  rw [verifier,List.nil_append]
  apply List.flatMap_eq_nil_iff.mpr
  intro t member
  apply t.interactionsWith_nil_of_channel_not_mem
  have used := EnsembleWitness.component_mem_tables_of_mem member
  change t.component ∈ (prior ctx).tables.set (allocator ctx).index.val AllocationSource.component at used
  rcases List.mem_or_eq_of_mem_set used with original | replaced
  · exact fun site => (old_distinct ctx _ ((prior ctx).tables_channels _ original site)).2 rfl
  · rw [replaced,AllocationSource.channels]
    intro site
    rcases List.mem_append.mp site with original | ticket
    · have reg : WriteAllocation.stepComponent ∈ (prior ctx).tables :=
        (allocator ctx).component_eq ▸ List.getElem_mem (allocator ctx).index.isLt
      exact (old_distinct ctx _ ((prior ctx).tables_channels _ reg original)).2 rfl
    · exact (by decide : "sp1.native.hint_suffix_occupancy" ≠ "sp1.native.hint_suffix_node") (congrArg RawChannel.name (List.mem_singleton.mp ticket))

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
