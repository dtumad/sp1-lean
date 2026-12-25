module

public import SP1Clean.Export.SparseHintPeakRows
public import SP1Clean.Export.BoundaryPayloadSourceRecords

/-! # Retaining the spatial publishers during constructive resource installation

The data-only compiler funds the spatial Byte providers, appends its counters, widens
the outgoing queue seal and installs the fresh occupancy rows. All earlier publisher
arrays outside that provider window survive these installations unchanged.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard HostResources WitnessGeneration
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

private theorem seal_cells (w : EnsembleWitness (HostResources.assembly ctx)) (state : HostHintQueue.State SP1Field)
    (i : ℕ) (other : i ≠ 109) :
    ((sealWitness ctx w state).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  unfold sealWitness TableSlot.installTable
  rw [EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_set,List.getElem?_set_ne]
  exact Ne.symm other

private theorem peak_cells (base : EnsembleWitness (HintPeaks.prior ctx)) (extra : List (Table SP1Field)) (reg)
    (i : ℕ) (inside : i < 123) :
    (((HintPeaks.appended ctx).extend ((HintPeaks.preserved ctx).symm.transport base) extra reg).tables.map Table.table)[i]? =
      (base.tables.map Table.table)[i]? := by
  rw [Ensemble.AppendedTables.extend_arrays, Ensemble.SameRows.arrays,List.getElem?_append_left]
  rw [List.length_map,← base.same_length,allocation_table_count]
  exact inside

private theorem peak_height (base : EnsembleWitness (HintPeaks.prior ctx)) (fixed fresh : Table SP1Field) (reg) :
    ((HintPeaks.appended ctx).extend ((HintPeaks.preserved ctx).symm.transport base) [fixed,fresh] reg).heights[124]? =
      some fresh.length := by
  have size : base.heights.length = 123 := by
    rw [EnsembleWitness.heights,List.length_map,← base.same_length,allocation_table_count]
  rw [Ensemble.AppendedTables.extend_heights,Ensemble.SameRows.heights,List.getElem?_append_right (by omega),size]
  rfl

/-- The 125-table compiler preserves every physical array of the funded host witness
except the outgoing queue seal. Its final table checks the nodes of the same
chronological WRITE entries with the padding prescribed by the demand table. -/
theorem compiled_host_cells
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    {counted : EnsembleWitness (withEventCounter ctx)} (was : countedWitness? execution preset = some counted)
    {w : EnsembleWitness (prior ctx)} (made : SparseTape.compileHintPeaks? ctx events = some w) :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    ∃ (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads counted)))
      (inputs : CompilerInputs ctx (fundedBase ctx counted typed)),
      (∀ i : Nat, i < 123 → i ≠ 109 → (w.tables.map Table.table)[i]? =
        ((HostResources.compile ctx (fundedBase ctx counted typed) inputs).tables.map Table.table)[i]?) ∧
      ∃ entries, WriteEffects.Witness.native? ctx.image ctx.source events (HintQueueReaders.freshDemand run).readers = some entries ∧
        w.heights[124]? = some (demandHeight (WriteEffects.Witness.inputs entries).nodes.length) := by
  intro run
  let data := ProverData.empty SP1Field
  let hint := ProverHint.empty SP1Field
  obtain ⟨_,_,_,_,base,_,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) execution preset data hint
  have same : counted = base := Option.some.inj (was.symm.trans (computed rfl rfl))
  subst counted
  let typed := rows.byteReaders
  let paid := fundedBase ctx base typed
  obtain ⟨inputs,computedHost⟩ := fundHost?_of_inputs ctx base typed (compiled_inputs (ctx := ctx) execution preset rows)
  let host := HostResources.compile ctx paid inputs
  let state := SparseTape.endQueue (SparseTape.observedRows execution preset).outgoing.1
  let sealed := sealWitness ctx host state
  have comp : SparseTape.compileAllocation? ctx events = some sealed := by
    rw [SparseTape.compileAllocation?, SparseTape.compileOrdered?_of_statement execution preset,Option.bind_some]
    change (((countedWitness? execution preset).bind (fundHost? ctx)).map _) = some sealed
    rw [computed rfl rfl,Option.bind_some,computedHost,Option.map_some]
  obtain ⟨entries,collected,_⟩ := rows.allocatorOrigin
  have peak := SparseTape.compileHintPeaks?_of_allocation execution preset comp collected
  rw [Option.some.inj (made.symm.trans peak)]
  refine ⟨typed,inputs,?_,entries,collected,?_⟩
  · intro i inside other
    exact (peak_cells (ctx := ctx) sealed _ _ i inside).trans (seal_cells host state i other)
  · apply (peak_height (ctx := ctx) sealed _ _ _).trans
    unfold HintOccupancy.freshFor HintNodeOccupancy.compiledTable Table.length
    erw [Table.ofInputs_length,guardedRows_length,HintOccupancy.fresh_height]

/-- The compiler preserves every early physical array of the jointly funded witness,
including the newly generated Byte and Range provider bank. -/
theorem compiled_funded_cells
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    {counted : EnsembleWitness (withEventCounter ctx)} (was : countedWitness? execution preset = some counted)
    {w : EnsembleWitness (prior ctx)} (made : SparseTape.compileHintPeaks? ctx events = some w) :
    ∃ typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads counted)), ∀ i : Nat, i < 109 →
      (w.tables.map Table.table)[i]? = ((fundedBase ctx counted typed).tables.map Table.table)[i]? := by
  obtain ⟨typed,_,before,_⟩ := compiled_host_cells execution preset was made
  refine ⟨typed,?_⟩
  intro i earlier
  rw [before i (by omega) (by omega),compile_arrays,List.getElem?_append_left]
  rw [List.length_map,← EnsembleWitness.same_length,withEventCounter_count]
  omega

/-- Every original spatial publisher array below the outgoing seal and outside the
Byte provider window is retained at its original position by the computed 125-table witness. -/
theorem compiled_publisher_cells
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    {counted : EnsembleWitness (withEventCounter ctx)} (was : countedWitness? execution preset = some counted)
    {w : EnsembleWitness (prior ctx)} (made : SparseTape.compileHintPeaks? ctx events = some w)
    (i : ℕ) (earlier : i < 109) (outside : i < 32 ∨ 55 ≤ i) :
    (w.tables.map Table.table)[i]? = (counted.tables.map Table.table)[i]? := by
  obtain ⟨typed,cells⟩ := compiled_funded_cells execution preset was made
  have inside : i < (HostResources.base ctx).tables.length := by rw [withEventCounter_count]; omega
  exact (cells i earlier).trans (fundedBase_cells ctx counted typed ⟨i,inside⟩ outside)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
