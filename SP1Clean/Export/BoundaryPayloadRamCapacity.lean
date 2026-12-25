module

public import SP1Clean.Export.BoundaryPayloadCompiledCells

/-! # Capacity of the eleven RAM publisher tables on the constructive spatial witness

The nine ordinary publisher buckets come from the padded instruction partition. The
two HINT_READ publishers have independent rounded demands paid by guest write bytes.
Both bounds include every original physical row, even when the source gate is zero.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard BoundaryPayload

/-- The physical ordinary RAM source occurrences, with zero multiplicities retained. -/
@[expose] def ordinaryRamSites (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) : ℕ :=
  (RamSources.instructions.attach.flatMap (fun i => ramOccurrences ctx w (.ordinary i.val i.property))).length

/-- The independently padded continuing and terminal word publishers. -/
@[expose] def hintRamSites (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) : ℕ :=
  (ramOccurrences ctx w (.hint false)).length + (ramOccurrences ctx w (.hint true)).length

/-- Number of raw source sites for the RAM receipt channel on the actual witness. -/
theorem ram_site_count (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) :
    (ramFamilies.flatMap (ramOccurrences ctx w)).length = ordinaryRamSites ctx w + hintRamSites ctx w := by
  simp [ramFamilies,ordinaryRamSites,hintRamSites,List.flatMap_map]

private theorem positions (f : RamSources.Family) :
    position (.inl f) < 109 ∧ (position (.inl f) < 32 ∨ 55 ≤ position (.inl f)) := by
  cases f with
  | ordinary id member =>
    have small := List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)
    rw [InstructionChipId.all_length] at small
    change 7 + InstructionChipId.all.idxOf id < 109 ∧ (7 + InstructionChipId.all.idxOf id < 32 ∨ 55 ≤ 7 + InstructionChipId.all.idxOf id)
    omega
  | hint last => cases last <;> decide

private theorem physical_cells (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) (f : RamSources.Family) :
    (w.tables.map Table.table)[position (.inl f)]? = some ((sourceSlot ctx (.inl f)).table w).table := by
  let slot := sourceSlot ctx (.inl f)
  have idx : slot.index.val = position (.inl f) := TableSlot.ofGetElem?_index _
  rw [← idx,List.getElem?_map,List.getElem?_eq_getElem (w.same_length ▸ slot.index.isLt),Option.map_some]
  rfl

private theorem size {ctx : InstalledAssembly.Context} {w : EnsembleWitness (prior ctx)} {f : RamSources.Family}
    : (ramOccurrences ctx w f).length = ((sourceSlot ctx (.inl f)).table w).length := List.length_map ..

private theorem select_le {α : Type*} (weight : α → ℕ) {xs ys : List α} (h : xs.Sublist ys) :
    (xs.map weight).sum ≤ (ys.map weight).sum := by
  induction h with
  | slnil => rfl
  | cons a _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons,List.sum_cons]; omega

/-- The original RAM receipt sites of this computed witness fit the precise padded
ordinary-event and HINT write-byte budgets, with no physical-height premise. -/
theorem compiled_ram_sites {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (prior ctx)}
    (made : SparseTape.compileHintPeaks? ctx events = some w) :
    ordinaryRamSites ctx w ≤ 2 * events.length ∧ 4 * hintRamSites ctx w ≤
      executionResources (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes := by
  let data := ProverData.empty SP1Field
  let hint := ProverHint.empty SP1Field
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    execution.1.mono (InstalledAssembly.nativeBounds preset)
  obtain ⟨mixed,route,packets,_,base,b,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) execution preset data hint
  let keys := WriteProbe.SparseBoundary.registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  let original := WriteMixedSourceTables.sourcesForKeys run route data hint keys
  have origin (f : RamSources.Family) :
      (w.tables.map Table.table)[position (.inl f)]? = (base.tables.map Table.table)[position (.inl f)]? :=
    compiled_publisher_cells execution preset (computed rfl rfl) made _ (positions f).1 (positions f).2
  have ordinary (id : InstructionChipId) (m : id ∈ RamSources.instructions) :
      (ramOccurrences ctx w (.ordinary id m)).length = (original (.ordinary id)).length := by
    let f := RamSources.Family.ordinary id m
    have physical := (physical_cells ctx w f).symm.trans ((origin f).trans (rows.placement.publisher_cells (.ordinary id)))
    exact size.trans (congrArg List.length (Option.some.inj physical))
  have word (last : Bool) : (ramOccurrences ctx w (.hint last)).length = WitnessGeneration.demandHeight
      (if last then (events.filterMap HintReadDemand.length?).length else HintReadDemand.continuing (events.filterMap HintReadDemand.length?)) := by
    let f := RamSources.Family.hint last
    have physical := congrArg (Option.map List.length) ((physical_cells ctx w f).symm.trans (origin f))
    have fromBase : some (((sourceSlot ctx (.inl f)).table w).length) = base.heights[position (.inl f)]? := by
      simpa only [EnsembleWitness.heights,List.getElem?_map,Option.map_map,Option.map_some,Function.comp_def,Table.length] using physical
    exact size.trans (Option.some.inj (fromBase.trans ((rows.hintRows.heights (w := base)).2 last)))
  constructor
  · let h (id : InstructionChipId) := (original (.ordinary id)).length
    have same : ordinaryRamSites ctx w = (RamSources.instructions.map h).sum := by
      unfold ordinaryRamSites
      rw [List.length_flatMap]
      suffices RamSources.instructions.attach.map (fun i => (ramOccurrences ctx w (.ordinary i.val i.property)).length) =
          RamSources.instructions.map h from congrArg List.sum this
      refine Eq.trans ?_ List.attach_map_val
      apply List.map_congr_left
      intro i _
      exact ordinary i.val i.property
    have bound := WriteMixedSourceTables.fetcher_heights run route data hint keys
    change ((WriteMixedSourceTables.instructionFetchers original).map Table.length).sum ≤ _ at bound
    simp only [WriteMixedSourceTables.instructionFetchers,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_def] at bound
    have selected := select_le h (show RamSources.instructions.Sublist InstructionChipId.all by decide)
    rw [same]
    exact selected.trans (Nat.le_add_right _ _ |>.trans bound)
  · rw [hintRamSites,word false,word true]
    exact (HintReadCapacity.demand_bounds execution.1.1.1.2).1

end SP1Clean.Export.NativeShard.SpatialReads.Payload
