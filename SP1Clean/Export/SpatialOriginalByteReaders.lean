import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Export.WriteOriginalByteDirections

/-! # Physical Byte readers in the original supervisor

The register and RAM finalizers use the stream with the spatial requests. Further
positions use either a rebuilt snapshot client or the instruction compiler's original
array. All three constructions retain the exact published bytes in the cumulative
witness. The marked program ROM has no Byte occurrences.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteSourceRegistry WriteObservationAssembly

private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
private abbrev finish (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

/-- The marked program ROM emits only fetches and its scalar event count. -/
theorem rom_silent (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (originalTable ctx w 6).interactionsWith byte = [] := by
  let c := FixedProgramProvider.EventCount.component (p := SP1Prime) (ProgramCounterInstallation.name (assembly ctx)) ctx.image
  have located : (withCumulativeResources ctx).tables[6]? = some c := by
    change (((withEventCounter ctx).tables.set 106 _ ++ [_,_])[6]?) = _
    rw [List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; decide),List.getElem?_set_ne (by decide)]
    change (((assembly ctx).tables.set 6 c ++ [_])[6]?) = _
    rw [List.getElem?_append_left (by rw [List.length_set,table_count]; decide),
      List.getElem?_set_self (by rw [table_count]; decide)]
  let slot := TableSlot.ofGetElem? located
  change (slot.table w).interactionsWith byte = []
  apply Table.interactionsWith_nil_of_channel_not_mem
  rw [slot.table_component]
  change byte ∉ (FixedProgramProvider.EventCount.circuit _ _).channels
  rw [FixedProgramProvider.EventCount.channels]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨ne_of_apply_ne RawChannel.name (by decide),ne_of_apply_ne RawChannel.arity (by change 4 ≠ 0; decide)⟩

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

private theorem funded_client_cells (i : Fin 98) (outside : i.val < 32 ∨ 55 ≤ i.val) :
    let run := release (ctx := ctx) execution bounds
    let client := WriteGeneratedByteClients.atIndex run routed (finish ctx) data hint ctx.header packets i outside
    ((fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).tables.map Table.table)[i.val]? = some client.table.table := by
  intro run client
  unfold fundedWitness
  apply assembled_original_cells
  apply client.cells

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- The two regenerated finalizers and every original nonprovider after the six boundary
rows issue only typed Byte pulls, counted on their actual cumulative witness tables. -/
theorem compiled_original_byte_readers (block added : List (Table F)) (roles extra) :
    let run := release (ctx := ctx) execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    ∀ i : Fin 98, 3 ≤ i.val → i.val ≠ 5 → (i.val < 32 ∨ 55 ≤ i.val) →
      WriteByteConsumers.Reads ((originalTable ctx (accountReads full) i).interactionsWith byte) := by
  intro run initial ordered spatial full i later notTerminal outside
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  have position :
      ((accountReads full).tables.map Table.table)[i.val]? = (ordered.tables.map Table.table)[i.val]? :=
    (cumulative_original_cells ctx full i).trans (event_original_cells ctx ordered block added roles extra i)
  by_cases rom : i.val = 6
  · obtain rfl : i = 6 := Fin.ext rom
    rw [rom_silent]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have certified (t : Table F)
      (registered : (base ctx.image ctx.source ctx.target (finish ctx)).tables[i.val]? = some t.component)
      (valid : t.Constraints ∧ t.Guarantees) (cells : (ordered.tables.map Table.table)[i.val]? = some t.table) :
      WriteByteConsumers.Reads ((originalTable ctx (accountReads full) i).interactionsWith byte) := by
    rw [original_table_ledger ctx _ i later rom t registered (position.trans cells) byte
      (ne_of_apply_ne RawChannel.name (by decide))]
    exact WriteByteConsumers.checked_table t (List.mem_of_getElem? registered) valid
      (fun _ used => WriteOriginalByteDirections.client _ _ _ _ registered outside used)
  by_cases boundary : i.val < 6
  · have fin (ram : Bool) (atSlot : i.val = WriteSourceRegistry.position (.finalizer ram)) :
        WriteByteConsumers.Reads ((originalTable ctx (accountReads full) i).interactionsWith byte) := by
      let id : Source := .finalizer ram
      let t := WriteMixedSourceTables.sourcesForKeys run routed data hint keys id
      apply certified t
      · rw [atSlot]
        exact (original_at _ _ _ _ id).trans (congrArg some (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys id).symm)
      · exact WriteMixedSourceTables.sourcesForKeys_valid run routed data hint keys id
      · rw [atSlot]
        exact OrderedGaps.source_arrays (ctx := ctx) execution bounds routed data hint packets prepared id
    by_cases first : i.val = 3
    · exact fin false first
    · exact fin true (show i.val = 4 by omega)
  have after : 6 ≤ i.val := by omega
  cases selected : SnapshotClients.roleAt i.val with
  | none =>
    let client := WriteGeneratedByteClients.atIndex run routed (finish ctx) data hint ctx.header packets i outside
    apply certified client.table client.component client.checked
    exact (OrderedGaps.retained_arrays ctx run.1 routed data hint packets initial i.val after selected).trans
      (funded_client_cells execution bounds routed data hint packets prepared i outside)
  | some item =>
    obtain ⟨role,ram⟩ := item
    have atSlot := SnapshotClients.positionOfRole selected
    let t := SnapshotClients.table ctx run.1 routed data hint keys role ram
    apply certified t
    · rw [← atSlot]
      exact (WriteMixedFixedResources.registered_at _ _ _ _ (role.resource ram)).trans
        (congrArg some (SnapshotClients.table_component ctx run.1 routed data hint keys role ram).symm)
    · exact SnapshotClients.table_valid ctx run.1 routed data hint keys role ram
    · rw [← atSlot]
      exact OrderedGaps.snapshot_client_cells ctx run.1 routed data hint packets initial role ram

end SP1Clean.Export.NativeShard.SpatialReads
