import SP1Clean.Export.NativeShardSourceCells
import SP1Clean.Export.OrderedSnapshotCompilation

/-! # Actual readback publishers on the spatial Memory witness

The two finalizer slots use the distinct original Memory keys and the x12 length
request. The other 29 publishers keep the arrays of their routed instructions, host
calls and refreshes at the same physical indices.
-/

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteSourceRegistry
open WriteObservationAssembly OrderedMemoryGapProviders
private abbrev F := ZMod SP1Prime

private theorem keep_after (ctx : InstalledAssembly.Context) (w : EnsembleWitness (NativeShard.assembly ctx))
    (ts : List (Terminal F)) (data : ProverData F) (fits) (opens : List (QuietOpening.Inputs F))
    (i : ℕ) (after : 6 ≤ i) :
    ((install ctx w ts data fits opens).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  let head := gapTables ctx.source.sail.memorySnapshot ts data fits opens
  let finals := finalTables ts data fits
  have first : head.length = 3 := rfl
  have second : finals.length = 3 := rfl
  rw [install_arrays]
  change ((head ++ (finals ++ w.tables.drop 6)).map Table.table)[i]? = _
  rw [List.getElem?_map,List.getElem?_append_right (by omega),first,List.getElem?_append_right (by omega),second,List.getElem?_drop,List.getElem?_map]
  congr 2
  omega

/-- All original positions after the Memory boundary, outside the six regenerated
fixed snapshot roles, keep their physical arrays when the gap publishers are installed. -/
theorem retained_arrays (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx)) (i : ℕ) (later : 6 ≤ i) (other : SnapshotClients.roleAt i = none) :
    ((withSnapshots ctx run routed data hint packets w).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  unfold withSnapshots
  rw [keep_after _ _ _ _ _ _ i later,SnapshotClients.install_other_arrays _ _ _ _ _ _ _ _ other]

/-- Each regenerated snapshot bank or target checker retains its cells after counting gaps. -/
theorem snapshot_client_cells (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx)) (role : SnapshotClients.Role) (ram : Bool) :
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    ((withSnapshots ctx run routed data hint packets w).tables.map Table.table)[WriteMixedFixedResources.position (role.resource ram)]? =
      some (SnapshotClients.table ctx run routed data hint keys role ram).table := by
  intro keys
  have later : 6 ≤ WriteMixedFixedResources.position (role.resource ram) := by cases role <;> cases ram <;> decide
  unfold withSnapshots
  rw [keep_after _ _ _ _ _ _ _ later]
  exact SnapshotClients.install_arrays ctx run routed data hint keys w role ram

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime))
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

/-- All 31 point-source tables agree with the physically installed arrays, including
both regenerated ordered finalizers and all padding. -/
theorem source_arrays (id : Source) :
    let run := release (ctx := ctx) execution bounds
    let w := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    ((withSnapshots ctx run.1 routed data hint packets w).tables.map Table.table)[position id]? =
      some (WriteMixedSourceTables.sourcesForKeys run routed data hint keys id).table := by
  intro run w keys
  rcases WriteMixedSourceTables.finalizer_or_later id with ⟨ram,rfl⟩ | after
  · unfold withSnapshots
    rw [install_arrays]
    cases ram <;> rfl
  · unfold withSnapshots
    rw [keep_after _ _ _ _ _ _ _ after,SnapshotClients.install_source_arrays]
    have rows := funded_source_arrays (ctx := ctx) execution bounds routed data hint packets prepared id
    rw [WriteMixedSourceTables.compiledSource_later _ _ _ _ _ _ after] at rows
    rw [WriteMixedSourceTables.sourcesForKeys_later _ _ _ _ _ _ after]
    exact rows

end SP1Clean.Export.NativeShard.OrderedGaps
