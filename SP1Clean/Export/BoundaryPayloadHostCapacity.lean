import SP1Clean.Export.BoundaryPayloadRamCapacity

/-! # Source-site geometry of both host publishers and the full receipt inventory -/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat WitnessGeneration Semantics Soundness Machine TraceGen FormalModel.Shard BoundaryPayload
private abbrev F := ZMod SP1Prime

private theorem slot_array {ens : Ensemble F SP1PublicIO} {c : Component F} (s : TableSlot ens.tables c) (w : EnsembleWitness ens) :
    (w.tables.map Table.table)[s.index.val]? = some (s.table w).table := by
  rw [List.getElem?_map,List.getElem?_eq_getElem (w.same_length ▸ s.index.isLt),Option.map_some]
  rfl

/-- The exact physical heights are the independently padded HINT_READ and WRITE call
counts. In the installed shard preset each publisher has at most 65,536 sites. -/
theorem compiled_host_sites {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (prior ctx)}
    (made : SparseTape.compileHintPeaks? ctx events = some w) :
    let read := (hostOccurrences ctx w .hintRead).length
    let write := (hostOccurrences ctx w .write).length
    read = demandHeight (events.filterMap HintReadDemand.length?).length ∧
    write = demandHeight (events.countP WriteObservations.isWriteCall) ∧ read ≤ 2^16 ∧ write ≤ 2^16 := by
  intro read write
  obtain ⟨_,_,_,_,base,_,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty F) (.empty F)
  have same (f : HostSources.Family) {component : Component F} (slot : TableSlot (withEventCounter ctx).tables component)
      (index : slot.index.val = position (.inr f)) : (hostOccurrences ctx w f).length = (slot.table base).length := by
    have bounds : position (.inr f) < 109 ∧ 55 ≤ position (.inr f) := by cases f <;> decide
    have kept := compiled_publisher_cells execution preset (computed rfl rfl) made _ bounds.1 (Or.inr bounds.2)
    have left := slot_array (sourceSlot ctx (.inr f)) w
    have right := slot_array slot base
    rw [show (sourceSlot ctx (.inr f)).index.val = position (.inr f) from TableSlot.ofGetElem?_index _] at left
    rw [index] at right
    exact (List.length_map ..).trans (congrArg List.length (Option.some.inj (left.symm.trans (kept.trans right))))
  have readAt := same .hintRead (HostResources.hintSlot ctx) rfl
  have writeAt := same .write (dispatchSlot ctx) rfl
  have named := (rows.hintRows.heights (w := base)).1
  have located := congrArg (Option.map List.length) (slot_array (HostResources.hintSlot ctx) base)
  rw [show (HostResources.hintSlot ctx).index.val = 63 from TableSlot.ofGetElem?_index _] at located
  have height : base.heights[63]? = some ((HostResources.hintSlot ctx).table base).length := by
    simpa only [EnsembleWitness.heights,List.getElem?_map,Option.map_map,Option.map_some,Function.comp_def,Table.length] using located
  have bound := (HostResources.compiled_hint_inputs (ctx := ctx) rows.hintRows).1
  rw [HostResources.hintWork,List.length_map] at bound
  exact ⟨readAt.trans (Option.some.inj (height.symm.trans named)),writeAt.trans rows.charges.dispatchHeight,
    readAt.le.trans bound,writeAt.le.trans rows.charges.height⟩

/-- All physical host-header occurrences include the separately padded HINT and WRITE
tables, even when their gate is zero. -/
theorem host_site_count (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) :
    (hostFamilies.flatMap (hostOccurrences ctx w)).length = (hostOccurrences ctx w .hintRead).length + (hostOccurrences ctx w .write).length := by
  simp [hostFamilies]

/-- Each active occurrence occupies one original site, preserving duplicates. -/
theorem original_site_bounds (ctx : InstalledAssembly.Context) (w : EnsembleWitness (prior ctx)) :
    (ramRecords ctx w).length ≤ ordinaryRamSites ctx w + hintRamSites ctx w ∧
    (hostRecords ctx w).length ≤ (hostOccurrences ctx w .hintRead).length + (hostOccurrences ctx w .write).length := by
  rw [← ram_site_count,← host_site_count]
  simp only [ramRecords,hostRecords,List.length_map]
  exact ⟨List.length_filter_le ..,List.length_filter_le ..⟩

/-- The complete original receipt list fits a 24-bit count. These bounds charge the
actual field-fitting shard preset and retain every genuine occurrence. -/
theorem compiled_source_counts {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (prior ctx)}
    (made : SparseTape.compileHintPeaks? ctx events = some w) :
    (ramRecords ctx w).length ≤ 2^23 ∧ (hostRecords ctx w).length ≤ 2^17 ∧
      (ramRecords ctx w).length + (hostRecords ctx w).length ≤ 2^23 + 2^17 := by
  obtain ⟨ordinary,words⟩ := compiled_ram_sites execution preset made
  obtain ⟨_,_,reads,writes⟩ := compiled_host_sites execution preset made
  obtain ⟨ram,host⟩ := original_site_bounds ctx w
  have eventsFit : events.length ≤ 2^21 := execution.1.1.work.1.trans preset.1
  have bytes : executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes ≤
      ctx.limits.writeBytes := execution.1.1.2.2.1 .writeBytes
  have limit : ctx.limits.writeBytes ≤ 2^24 := preset.2.2.2.1
  omega

end SP1Clean.Export.NativeShard.SpatialReads.Payload
