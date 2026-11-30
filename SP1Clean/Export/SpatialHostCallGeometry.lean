import SP1Clean.Export.MixedHostCallTables
import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Export.SpatialRetainedObserverRows
import SP1Clean.Export.SpatialReadBlock

/-! # The full physical HostCall ledger after spatial packet replacement

The ordered Memory installation preserves the genuine supervisor traffic. The only
observer contribution is the rebuilt WRITE packet, including its disabled padding.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly WriteSourceRegistry
open WriteProbe WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime
private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
private abbrev ch := (HostCallChip.channel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context}

private theorem outside {c : Component F} (absent : ch.name ∉ c.circuit.channels.map RawChannel.name) :
    ch ∉ c.circuit.channels := fun h => absent (List.mem_map_of_mem h)

private theorem snapshot_scope (ctx : InstalledAssembly.Context) : SnapshotLedgerScope ctx ch where
  original id := by
    cases id <;> apply outside
    case registers =>
      change ch.name ∉ (ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _
      rw [MemorySnapshot.registerTable]
      exact of_decide_eq_true rfl
    all_goals exact of_decide_eq_true rfl
  finals c used := by
    simp only [OrderedGaps.finalComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> apply outside <;> exact of_decide_eq_true rfl
  gap := ne_of_apply_ne RawChannel.name (by decide)
  clients role ram := by
    cases role <;> cases ram <;> apply outside
    all_goals first | exact of_decide_eq_true rfl | change ch.name ∉ [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name]
    rw [MemorySnapshot.registerTable]
    exact of_decide_eq_true rfl

private theorem packet_values (b : Block) (roles : b.previous.map Table.component = packetComponents) :
    b.previous.flatMap (·.interactionsWith ch) = b.packet.interactionsWith ch := by
  change [b.point.component,b.probe.component,b.packet.component,b.spans.component,b.words.component] = [_,_,_,_,_] at roles
  simp only [List.cons.injEq, and_true] at roles
  obtain ⟨point,probe,_,span,word⟩ := roles
  have empty (t : Table F) (absent : ch.name ∉ t.component.circuit.channels.map RawChannel.name) :
      t.interactionsWith ch = [] := t.interactionsWith_nil_of_channel_not_mem (outside absent)
  simp only [Block.previous,List.flatMap_cons,List.flatMap_nil,
    empty b.point (by rw [point]; exact of_decide_eq_true rfl),empty b.probe (by rw [probe]; exact of_decide_eq_true rfl),
    empty b.spans (by rw [span]; exact of_decide_eq_true rfl),empty b.words (by rw [word]; exact of_decide_eq_true rfl),
    List.nil_append,List.append_nil]

private theorem added_empty (b : Block) (roles : b.added.map Table.component = extra ctx) :
    b.added.flatMap (·.interactionsWith ch) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t used
  apply t.interactionsWith_nil_of_channel_not_mem
  apply outside
  have mem : t.component ∈ extra ctx := roles ▸ List.mem_map_of_mem used
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq <;> rw [eq]
  all_goals
    change ch.name ∉ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _
    rw [QuietOpening.source,ByteMemory.wordTable]
    exact of_decide_eq_true rfl

private theorem tail_empty {suffix : List (Table F)} (registered : suffix.map Table.component = tables ctx.source ctx.target) :
    (suffix.drop 5).flatMap (·.interactionsWith ch) = [] := by
  have no : ch.name ∉ ((tables ctx.source ctx.target).drop 5).flatMap (fun c => c.circuit.channels.map RawChannel.name) :=
    of_decide_eq_true rfl
  apply List.flatMap_eq_nil_iff.mpr
  intro t seen
  apply t.interactionsWith_nil_of_channel_not_mem
  apply outside
  intro used
  apply no
  rw [← registered,← List.map_drop]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem seen,used⟩

private theorem packet_registered_host (ctx : InstalledAssembly.Context) :
    ch ∈ (preprocessing ctx.image ctx.source ctx.target (last ctx)).channels := by
  let slot := packetSlot ctx.image ctx.source ctx.target (last ctx)
  exact (preprocessing ctx.image ctx.source ctx.target (last ctx)).tables_channels _ (slot.component_eq ▸ List.getElem_mem slot.index.isLt)
    (show ch ∈ WritePacket.component.circuit.channels from List.mem_cons_self)

private theorem registry_lift (seen : ch ∈ (observer ctx).channels) : ch ∈ (assembly ctx).channels :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ seen)))

variable {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev native : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly OrderedGaps.withSnapshots
  ProgramCounterInstallation.compile CumulativeInstallation.compile fundedWitness install

/-- All 123 tables and the verifier contribute precisely the original mixed producer,
twenty-one physical original receivers, and the newly installed WRITE receiver. -/
theorem compiled_host_call_geometry (b : Block) {original : Source → Table F} {reg} (cert : b.Certified ctx original reg) :
    let run := native (ctx := ctx) execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith ch = (MixedSyscallTable.table mixed data hint (WriteMixedSourceTables.heights run routed).ecall).interactionsWith ch ++
      (MixedHostCallTables.handlers.flatMap fun h => (MixedHostCallTables.table run routed data h).interactionsWith ch) ++ b.packet.interactionsWith ch := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let originalSupervisor := WriteGeneratedByteClients.supervisor run routed (last ctx) data hint ctx.header packets bank
  have pre := packet_registered_host ctx
  have registry : ch ∈ (observer ctx).channels := List.mem_append_left _ pre
  have spatialReg := registry_lift registry
  have old := fundedWitness_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared ch registry
    (ne_of_apply_ne RawChannel.name (by decide))
  have allOld := ((snapshot_scope ctx).ordered run.1 routed data hint packets initial).trans old
  change ordered.interactionsWith ch = (withPublicChecks (build originalSupervisor suffix prepared.registered)).interactionsWith ch at allOld
  rw [withPublicChecks_ledger _ ch pre (by decide), build_ledger,installSources_ledger _ ch (ne_of_apply_ne RawChannel.name (by decide))] at allOld
  have tail := ordered_observer_slice (ctx := ctx) execution bounds routed data hint packets prepared 0 (by decide) ch (ne_of_apply_ne RawChannel.name (by decide))
  have parts := congrArg (List.flatMap (fun t : Table F => t.interactionsWith ch)) (List.take_append_drop 98 ordered.tables)
  change ordered.verifierInteractionsWith ch ++ ordered.tables.flatMap _ = _ at allOld
  rw [← parts,List.flatMap_append,show (ordered.tables.drop 98).flatMap _ = _ from tail,← List.append_assoc] at allOld
  have head := List.append_cancel_right allOld
  have after := retained_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared ch (ne_of_apply_ne RawChannel.name (by decide))
  have keep := (CumulativeInstallation.compile_prior (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes ch (List.mem_cons_of_mem _ spatialReg)).trans
    (ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events ch spatialReg)
  rw [show full.interactionsWith ch = spatial.interactionsWith ch from keep,install_ledger,
    show (ordered.tables.drop 103).flatMap _ = _ from after,tail_empty (ctx := ctx) prepared.registered,
    packet_values b cert.previous_roles,added_empty b cert.added_roles,List.append_nil,List.append_nil,← List.append_assoc,head]
  rw [MixedHostCallTables.ledger run routed data hint (last ctx) ctx.header packets bank]

end SP1Clean.Export.NativeShard.SpatialReads
