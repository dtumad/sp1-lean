module

import SP1Clean.Export.SpatialReadLedgerRegistry
public import SP1Clean.Export.MixedHostCallTables
public import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Export.SpatialRetainedObserverRows
public import SP1Clean.Export.SpatialReadBlock

/-! # The full physical HostCall ledger after spatial packet replacement

The ordered Memory installation preserves the genuine supervisor traffic. The only
observer contribution is the rebuilt WRITE packet, including its disabled padding.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly WriteSourceRegistry
open WriteProbe WriteProbe.AccessInventory
variable {ctx : InstalledAssembly.Context}

private theorem outside {c : Component SP1Field} (absent : (HostCallChip.channel (p := SP1Prime)).toRaw.name ∉ c.circuit.channels.map RawChannel.name) :
    HostCallChip.channel.toRaw ∉ c.circuit.channels := fun h => absent (List.mem_map_of_mem h)

private theorem snapshot_scope (ctx : InstalledAssembly.Context) : SnapshotLedgerScope ctx HostCallChip.channel.toRaw where
  original id := by
    cases id <;> apply outside
    case registers =>
      change (HostCallChip.channel (p := SP1Prime)).toRaw.name ∉ (ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _
      rw [MemorySnapshot.registerTable]
      exact of_decide_eq_true rfl
    all_goals exact of_decide_eq_true rfl
  finals c used := by
    simp only [OrderedGaps.finalComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> apply outside <;> exact of_decide_eq_true rfl
  gap := ne_of_apply_ne RawChannel.name (by decide)
  clients role ram := by
    cases role <;> cases ram <;> apply outside
    all_goals first | exact of_decide_eq_true rfl | change (HostCallChip.channel (p := SP1Prime)).toRaw.name ∉ [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name]
    rw [MemorySnapshot.registerTable]
    exact of_decide_eq_true rfl

private theorem packet_values (b : Block) (roles : b.previous.map Table.component = packetComponents) :
    b.previous.flatMap (·.interactionsWith HostCallChip.channel.toRaw) = b.packet.interactionsWith HostCallChip.channel.toRaw := by
  change [b.point.component,b.probe.component,b.packet.component,b.spans.component,b.words.component] = [_,_,_,_,_] at roles
  simp only [List.cons.injEq, and_true] at roles
  obtain ⟨point,probe,_,span,word⟩ := roles
  have empty (t : Table SP1Field) (absent : (HostCallChip.channel (p := SP1Prime)).toRaw.name ∉ t.component.circuit.channels.map RawChannel.name) :
      t.interactionsWith HostCallChip.channel.toRaw = [] := t.interactionsWith_nil_of_channel_not_mem (outside absent)
  simp only [Block.previous,List.flatMap_cons,List.flatMap_nil,
    empty b.point (by rw [point]; exact of_decide_eq_true rfl),empty b.probe (by rw [probe]; exact of_decide_eq_true rfl),
    empty b.spans (by rw [span]; exact of_decide_eq_true rfl),empty b.words (by rw [word]; exact of_decide_eq_true rfl),
    List.nil_append,List.append_nil]

private theorem added_empty (b : Block) (roles : b.added.map Table.component = extra ctx) :
    b.added.flatMap (·.interactionsWith HostCallChip.channel.toRaw) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t used
  apply t.interactionsWith_nil_of_channel_not_mem
  apply outside
  have mem : t.component ∈ extra ctx := roles ▸ List.mem_map_of_mem used
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq <;> rw [eq]
  all_goals
    change (HostCallChip.channel (p := SP1Prime)).toRaw.name ∉ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _
    rw [QuietOpening.source,ByteMemory.wordTable]
    exact of_decide_eq_true rfl

private theorem packet_registered_host (ctx : InstalledAssembly.Context) :
    HostCallChip.channel.toRaw ∈ (preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
  let slot := packetSlot ctx.image ctx.source ctx.target ctx.rebasedHintQueue
  exact (preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables_channels _ (slot.component_eq ▸ List.getElem_mem slot.index.isLt)
    (show HostCallChip.channel.toRaw ∈ WritePacket.component.circuit.channels from List.mem_cons_self)

private theorem registry_lift (seen : HostCallChip.channel.toRaw ∈ (observer ctx).channels) : HostCallChip.channel.toRaw ∈ (assembly ctx).channels :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ seen)))

variable {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly OrderedGaps.withSnapshots
  CumulativeInstallation.compile fundedWitness install

/-- All 123 tables and the verifier contribute precisely the original mixed producer,
twenty-one physical original receivers, and the newly installed WRITE receiver. -/
theorem compiled_host_call_geometry (b : Block) {original : Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg) :
    let run := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith HostCallChip.channel.toRaw = (MixedSyscallTable.table mixed data hint (WriteMixedSourceTables.heights run routed).ecall).interactionsWith HostCallChip.channel.toRaw ++
      (MixedHostCallTables.handlers.flatMap fun h => (MixedHostCallTables.table run routed data h).interactionsWith HostCallChip.channel.toRaw) ++ b.packet.interactionsWith HostCallChip.channel.toRaw := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let originalSupervisor := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have pre := packet_registered_host ctx
  have registry : HostCallChip.channel.toRaw ∈ (observer ctx).channels := List.mem_append_left _ pre
  have spatialReg := registry_lift registry
  have old := fundedWitness_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared HostCallChip.channel.toRaw registry
    (ne_of_apply_ne RawChannel.name (by decide))
  have allOld := ((snapshot_scope ctx).ordered run.1 routed data hint packets initial).trans old
  change ordered.interactionsWith HostCallChip.channel.toRaw = (withPublicChecks (build originalSupervisor suffix prepared.registered)).interactionsWith HostCallChip.channel.toRaw at allOld
  rw [withPublicChecks_ledger _ HostCallChip.channel.toRaw pre (by decide), build_ledger,installSources_ledger _ HostCallChip.channel.toRaw (ne_of_apply_ne RawChannel.name (by decide))] at allOld
  have tail := ordered_observer_slice (ctx := ctx) execution bounds routed data hint packets prepared 0 HostCallChip.channel.toRaw
    (ne_of_apply_ne RawChannel.name (by decide))
  have parts := congrArg (List.flatMap (fun t : Table SP1Field => t.interactionsWith HostCallChip.channel.toRaw))
    (List.take_append_drop (packetWindow ctx).start ordered.tables)
  change ordered.verifierInteractionsWith HostCallChip.channel.toRaw ++ ordered.tables.flatMap _ = _ at allOld
  rw [← parts, List.flatMap_append,
    show (ordered.tables.drop (packetWindow ctx).start).flatMap _ = _ from tail, ← List.append_assoc] at allOld
  have head := List.append_cancel_right allOld
  have keep := (CumulativeInstallation.compile_prior (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes HostCallChip.channel.toRaw (List.mem_cons_of_mem _ spatialReg)).trans
    (ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events HostCallChip.channel.toRaw spatialReg)
  rw [show full.interactionsWith HostCallChip.channel.toRaw = spatial.interactionsWith HostCallChip.channel.toRaw from keep,install_ledger,
    after_packet_silent ctx HostCallChip.channel.toRaw ordered (of_decide_eq_true rfl),
    packet_values b cert.previous_roles,added_empty b cert.added_roles,List.append_nil,List.append_nil,← List.append_assoc,head]
  rw [MixedHostCallTables.ledger run routed data hint ctx.rebasedHintQueue ctx.header packets bank]

end SP1Clean.Export.NativeShard.SpatialReads
