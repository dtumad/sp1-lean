import SP1Clean.Export.NativeShardCompilation

/-! # Physical Memory publishers on the funded native shard

The supervisor decoration, public WRITE checks and the immutable declaration bank preserve
every original row array. This identifies all 31 actual readback publishers, including
the disabled occurrences, on the same public witness.
-/

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard
  WriteObservationAssembly WriteSourceRegistry WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (data : ProverData F)

private theorem append_at {α : Type*} {i : ℕ} {xs : List α} {a : α} (member : xs[i]? = some a) (tail : List α) :
    (xs ++ tail)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp member).1]
  exact member

private theorem build_at {image : ProgramImage} {source target : ExecutionSnapshot} {last : HostHintQueue.State F}
    (original : EnsembleWitness (base image source target last)) (suffix : List (Table F))
    (registered : suffix.map Table.component = tables source target) {i : ℕ} {cells : List (Array F)}
    (found : (original.tables.map Table.table)[i]? = some cells) :
    ((build original suffix registered).tables.map Table.table)[i]? = some cells := by
  unfold build
  rw [Ensemble.AppendedTables.extend_arrays]
  apply append_at
  rw [installSources,Ensemble.SameRows.arrays]
  exact found

private theorem declarations_at (obs : EnsembleWitness (observer ctx)) {i : ℕ} {cells : List (Array F)}
    (found : (obs.tables.map Table.table)[i]? = some cells) :
    ((statementWitness (ctx := ctx) execution obs data).tables.map Table.table)[i]? = some cells := by
  change ((withFundedDeclarations (ctx := ctx) execution obs data).tables.map Table.table)[i]? = _
  unfold withFundedDeclarations appendDeclaration
  rw [Ensemble.AppendedTables.extend_arrays]
  exact append_at found _

attribute [local irreducible] WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing
  WriteObservationAssembly.withCursors WriteObservationAssembly.assembly HostLocalCore.tables LocalCore.tables
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views

/-- Each original physical array survives the entire canonical witness construction. -/
theorem assembled_original_cells
    (original : EnsembleWitness (base ctx.image ctx.source ctx.target (SP1Clean.HostHintQueueBoundary.initial ctx.target.host.io.hints)))
    (suffix : List (Table F)) (registered : suffix.map Table.component = tables ctx.source ctx.target)
    {i : ℕ} {cells : List (Array F)} (found : (original.tables.map Table.table)[i]? = some cells) :
    ((statementWitness (ctx := ctx) execution (withPublicChecks (build original suffix registered)) data).tables.map Table.table)[i]? = some cells := by
  have built := build_at original suffix registered found
  exact declarations_at execution data (withPublicChecks (build original suffix registered)) built

/-- Each observer suffix array preserves its input cells through the public declaration installation. -/
theorem assembled_suffix_cells
    (original : EnsembleWitness (base ctx.image ctx.source ctx.target (SP1Clean.HostHintQueueBoundary.initial ctx.target.host.io.hints)))
    (suffix : List (Table F)) (registered : suffix.map Table.component = tables ctx.source ctx.target)
    {i : ℕ} {cells : List (Array F)} (found : (suffix.map Table.table)[i]? = some cells) :
    ((statementWitness (ctx := ctx) execution (withPublicChecks (build original suffix registered)) data).tables.map Table.table)[98 + i]? =
      some cells := by
  apply declarations_at execution data (withPublicChecks (build original suffix registered))
  change ((build original suffix registered).tables.map Table.table)[98 + i]? = _
  unfold build
  have size : (original.tables.map Table.table).length = 98 :=
    (List.length_map ..).trans (original.same_length.symm.trans (base_length ..))
  rw [Ensemble.AppendedTables.extend_arrays,installSources,Ensemble.SameRows.arrays,List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left]
  exact found

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime))
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

/-- All 31 original publishers in the public witness contain the actual generated arrays. -/
theorem funded_source_arrays (id : Source) :
    ((fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).tables.map Table.table)[position id]? =
      some (WriteMixedSourceTables.compiledSource (release (ctx := ctx) execution bounds) routed data hint packets id).table := by
  let run := release (ctx := ctx) execution bounds
  let finish := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let inputs := WriteGeneratedByteClients.demand run routed finish data hint ctx.header packets suffix
  have limbs := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  let typed := WriteGeneratedByteClients.reads run routed finish data hint ctx.header packets limbs suffix prepared.byteReads
  let prior := supervisorFromReads run routed finish data hint ctx.header packets inputs typed
  let slot := originalSlot ctx.image ctx.source ctx.target finish id
  have inside : position id < prior.tables.length := by
    rw [← prior.same_length,← originalSlot_index ctx.image ctx.source ctx.target finish id]
    exact slot.index.isLt
  have first : prior.tables[slot.index.val]? = some (raw prior id) := List.getElem?_eq_getElem _
  change prior.tables[(originalSlot ctx.image ctx.source ctx.target finish id).index.val]? = _ at first
  rw [originalSlot_index] at first
  have cells : (raw prior id).table = (WriteMixedSourceTables.compiledSource run routed data hint packets id).table := by
    unfold prior supervisorFromReads WriteGeneratedByteClients.supervisor
    apply WriteMixedSourceTables.compiledSource_rows
  apply assembled_original_cells execution data prior suffix prepared.registered
  rw [List.getElem?_map,first,Option.map_some,cells]

end SP1Clean.Export.NativeShard
