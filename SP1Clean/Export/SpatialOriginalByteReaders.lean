module

public import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Export.WriteOriginalByteDirections
public import SP1Clean.Export.NativeShardCompilation
public import SP1Clean.Export.OrderedSnapshotCompilation
import SP1Clean.Export.OrderedSnapshotSources

/-! # Physical Byte readers in the original supervisor

The register and RAM finalizers use the stream with the spatial requests. Further
positions use either a rebuilt snapshot client or the instruction compiler's original
array. All three constructions retain the exact published bytes in the cumulative
witness. The marked program ROM has no Byte occurrences.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteSourceRegistry WriteObservationAssembly

/-- The marked program ROM emits only fetches and its scalar event count. -/
theorem rom_silent (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (originalTable ctx w 6).interactionsWith Channels.byteChannel.toRaw = [] := by
  let slot := resourceSlot ctx (countedProgramSlot ctx) (by change (6 : ℕ) ≠ 106; decide)
  change (slot.table w).interactionsWith Channels.byteChannel.toRaw = []
  apply Table.interactionsWith_nil_of_channel_not_mem
  rw [slot.table_component]
  change Channels.byteChannel.toRaw ∉ (FixedProgramProvider.EventCount.circuit _ _).channels
  rw [FixedProgramProvider.EventCount.channels]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨ne_of_apply_ne RawChannel.name (by decide),ne_of_apply_ne RawChannel.arity (by change 4 ≠ 0; decide)⟩

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime))
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private theorem funded_client_cells (i : Fin 98) (outside : i.val < 32 ∨ 55 ≤ i.val) :
    let run := execution.1.mono bounds
    let client := WriteGeneratedByteClients.atIndex run routed ctx.rebasedHintQueue data hint ctx.header packets i outside
    ((fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).tables.map Table.table)[i.val]? = some client.table.table := by
  intro run client
  unfold fundedWitness
  apply assembled_original_cells
  apply client.cells

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- The two regenerated finalizers and every original nonprovider after the six boundary
rows issue only typed Byte pulls, counted on their actual cumulative witness tables. -/
theorem compiled_original_byte_readers (block added : List (Table SP1Field)) (roles extra) :
    let run := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    ∀ i : Fin 98, 3 ≤ i.val → i.val ≠ 5 → (i.val < 32 ∨ 55 ≤ i.val) →
      WriteByteConsumers.Reads ((originalTable ctx (accountReads full) i).interactionsWith Channels.byteChannel.toRaw) := by
  intro run initial ordered spatial full i later notTerminal outside
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  have position :
      ((accountReads full).tables.map Table.table)[i.val]? = (ordered.tables.map Table.table)[i.val]? :=
    (cumulative_original_cells ctx full i).trans (event_original_cells ctx ordered block added roles extra i)
  by_cases rom : i.val = 6
  · obtain rfl : i = 6 := Fin.ext rom
    rw [rom_silent]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have certified (t : Table SP1Field)
      (registered : (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? = some t.component)
      (valid : t.Constraints ∧ t.Guarantees) (cells : (ordered.tables.map Table.table)[i.val]? = some t.table) :
      WriteByteConsumers.Reads ((originalTable ctx (accountReads full) i).interactionsWith Channels.byteChannel.toRaw) := by
    rw [original_table_ledger ctx _ i later rom t registered (position.trans cells) Channels.byteChannel.toRaw
      (ne_of_apply_ne RawChannel.name (by decide))]
    exact WriteByteConsumers.checked_table t (List.mem_of_getElem? registered) valid
      (fun _ used => WriteOriginalByteDirections.client _ _ _ _ registered outside used)
  by_cases boundary : i.val < 6
  · have fin (ram : Bool) (atSlot : i.val = WriteSourceRegistry.position (.finalizer ram)) :
        WriteByteConsumers.Reads ((originalTable ctx (accountReads full) i).interactionsWith Channels.byteChannel.toRaw) := by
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
    let client := WriteGeneratedByteClients.atIndex run routed ctx.rebasedHintQueue data hint ctx.header packets i outside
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
