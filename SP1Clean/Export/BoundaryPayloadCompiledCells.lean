import SP1Clean.Export.SparseHintPeakRows
import SP1Clean.Export.BoundaryPayloadSourceRecords

/-! # Retaining the spatial publishers during constructive resource installation

The data-only compiler funds the spatial Byte providers, appends its counters, widens
the outgoing queue seal and installs the fresh occupancy rows. All earlier publisher
arrays outside that provider window survive these installations unchanged.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard HostResources
private abbrev F := ZMod SP1Prime
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

private theorem seal_cells (w : EnsembleWitness (HostResources.assembly ctx)) (state : HostHintQueue.State F)
    (i : ℕ) (earlier : i < 109) : ((sealWitness ctx w state).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  unfold sealWitness TableSlot.installTable
  rw [EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_set,List.getElem?_set_ne]
  change 109 ≠ i
  omega

private theorem peak_cells (base : EnsembleWitness (HintPeaks.prior ctx)) (extra : List (Table F)) (reg)
    (i : ℕ) (earlier : i < 109) :
    (((HintPeaks.appended ctx).extend ((HintPeaks.preserved ctx).symm.transport base) extra reg).tables.map Table.table)[i]? =
      (base.tables.map Table.table)[i]? := by
  rw [Ensemble.AppendedTables.extend_arrays, Ensemble.SameRows.arrays,List.getElem?_append_left]
  rw [List.length_map,← base.same_length]
  exact earlier.trans_le (by rw [show (HintPeaks.prior ctx).tables.length = 123 from allocation_table_count ctx]; decide)

/-- Every original spatial publisher array below the outgoing seal and outside the
Byte provider window is retained at its original position by the computed 125-table witness. -/
theorem compiled_publisher_cells
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    {counted : EnsembleWitness (withEventCounter ctx)} (was : countedWitness? execution preset = some counted)
    {w : EnsembleWitness (prior ctx)} (made : SparseTape.compileHintPeaks? ctx events = some w)
    (i : ℕ) (earlier : i < 109) (outside : i < 32 ∨ 55 ≤ i) :
    (w.tables.map Table.table)[i]? = (counted.tables.map Table.table)[i]? := by
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  obtain ⟨mixed,route,packets,_,base,b,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) execution preset data hint
  have same : counted = base := Option.some.inj (was.symm.trans (computed rfl rfl))
  subst counted
  let typed := rows.byteReaders
  let paid := fundedBase ctx base typed
  have inputs : CompilerInputs ctx paid := (compiled_inputs (ctx := ctx) execution preset rows).of_rows
    (funded_slot_cells ctx base typed (dispatchSlot ctx) (Or.inr (by change 55 ≤ 106; decide)))
    (funded_slot_cells ctx base typed (hintSlot ctx) (Or.inr (by change 55 ≤ 63; decide)))
  let host := HostResources.compile ctx paid inputs
  have computedHost : fundHost? ctx base = some host := by
    simp only [fundHost?,ByteFunding.replace?_of_readers ctx (accountReads base) typed,Bind.bind,Option.bind_some]
    exact compile?_of_inputs ctx paid inputs
  let state := SparseTape.endQueue (SparseTape.observedRows execution preset).outgoing.1
  let sealed := sealWitness ctx host state
  have comp : SparseTape.compileAllocation? ctx events = some sealed := by
    rw [SparseTape.compileAllocation?, SparseTape.compileOrdered?_of_statement execution preset,Option.bind_some]
    change (((countedWitness? execution preset).bind (fundHost? ctx)).map _) = some sealed
    rw [computed rfl rfl,Option.bind_some,computedHost,Option.map_some]
  obtain ⟨_,_,_,entries,collected,_⟩ := SparseTape.compileAllocation?_of_statement execution preset
  have peak := SparseTape.compileHintPeaks?_of_allocation execution preset comp collected
  have atPeak := congrArg (fun o : EnsembleWitness (prior ctx) => (o.tables.map Table.table)[i]?) (Option.some.inj (made.symm.trans peak))
  apply atPeak.trans
  apply (peak_cells (ctx := ctx) sealed _ _ i earlier).trans
  apply (seal_cells host state i earlier).trans
  have n : i < (HostResources.base ctx).tables.length := by rw [show (HostResources.base ctx).tables.length = 121 from withEventCounter_count ctx]; omega
  rw [show host.tables.map Table.table = _ from compile_arrays ctx paid inputs,List.getElem?_append_left (by rw [List.length_map,← paid.same_length]; exact n)]
  exact fundedBase_cells ctx base typed ⟨i,n⟩ outside

end SP1Clean.Export.NativeShard.SpatialReads.Payload
