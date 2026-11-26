import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialRetainedLedgers
import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Soundness.LocalCoreState

/-! # Physical CPU State edges on the spatial shard

The verifier closes the chronological chain, and the instruction, StateBump, checkpoint
and ECALL tables supply its interior. Every disabled row keeps its two physical sites.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteSourceRegistry WriteProbe SnapshotMemoryEnsemble
private abbrev F := ZMod SP1Prime
private abbrev bus := (Channels.stateChannel (p := SP1Prime)).toRaw
private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

private theorem outside (c : Component F) (quiet : "SP1State" ∉ c.circuit.channels.map RawChannel.name) :
    bus ∉ c.circuit.channels := fun member => quiet (List.mem_map_of_mem member)

/-- Each replaced or added spatial component is silent on CPU State. -/
theorem cpuState_retained (ctx : InstalledAssembly.Context) : RetainedLedger ctx bus where
  original id := by
    cases id <;> apply outside
    case registers =>
      change "SP1State" ∉ (ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _
      rw [MemorySnapshot.registerTable]
      exact of_decide_eq_true rfl
    all_goals exact of_decide_eq_true rfl
  finals c used := by
    simp only [OrderedGaps.finalComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> apply outside <;> exact of_decide_eq_true rfl
  gap := ne_of_apply_ne RawChannel.name (by decide)
  clients role ram := by
    cases role <;> cases ram <;> apply outside
    all_goals first | exact of_decide_eq_true rfl | change "SP1State" ∉ [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name]
    rw [MemorySnapshot.registerTable]
    exact of_decide_eq_true rfl
  packet c used := by
    simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> apply outside <;> exact of_decide_eq_true rfl
  added c used := by
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> apply outside
    all_goals
      change "SP1State" ∉ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _
      rw [QuietOpening.source,ByteMemory.wordTable]
      exact of_decide_eq_true rfl

private theorem original_registered (ctx : InstalledAssembly.Context) :
    bus ∈ (base ctx.image ctx.source ctx.target (last ctx)).channels := by
  apply (base ctx.image ctx.source ctx.target (last ctx)).tables_channels _
    (List.mem_of_getElem? (stateBump_at ctx.image ctx.source ctx.target (last ctx)))
  repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem observer_registered (ctx : InstalledAssembly.Context) : bus ∈ (observer ctx).channels := by
  apply List.mem_append_left
  change bus ∈ WriteObservationAssembly.channels ++ (withSources ctx.image ctx.source ctx.target (last ctx)).channels
  rw [channels_eq]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (original_registered ctx))

/-- All signed and disabled CPU State occurrences of a physical local core, in ledger order.
The legacy checkpoint contributes a full pair for each of its physical rows. -/
noncomputable def cpuStateRows {image : ProgramImage} {s : ExecutionSnapshot}
    (w : EnsembleWitness (LocalCore.ensemble (p := SP1Prime) image s)) : List (TypedInteraction (Channels.stateChannel (p := SP1Prime))) :=
  statePairInteractions 1 (finalBoundaryStateMessage w.publicInput, initialBoundaryStateMessage w.publicInput) ++
    (LocalCore.instructionRows w).flatMap (fun r =>
      statePairInteractions (r.toChipRow w.data).is_real (decodedStateEdge w.data r)) ++
    (LocalCore.systemTable w 1).table.flatMap (fun cells =>
      let r := stateBumpRow w.data cells
      statePairInteractions r.is_real (StateBumpChip.pulledMessage r, StateBumpChip.pushedMessage r)) ++
    (LocalCore.systemTable w 2).table.flatMap (fun cells =>
      let r := haltRow w.data cells
      statePairInteractions r.is_real (HaltChip.statePulledMessage r, HaltChip.statePushedMessage r)) ++
    (LocalCore.systemTable w 3).table.flatMap (fun cells =>
      let r := syscallInstrsRow w.data cells
      statePairInteractions r.is_real (SyscallInstrsChip.statePulledMessage r, SyscallInstrsChip.statePushedMessage r))

private theorem native_registered (ctx : InstalledAssembly.Context) : bus ∈ (NativeShard.assembly ctx).channels :=
  List.mem_append_left _ (List.mem_append_left _ (observer_registered ctx))

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev native : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly OrderedGaps.withSnapshots
  ProgramCounterInstallation.compile CumulativeInstallation.compile fundedWitness install

/-- The actual verifier and 123 physical tables retain the projected generated CPU edges
in order, including their gate values, message fields, and all padding. -/
theorem compiled_cpu_state_geometry (block added : List (Table F)) (roles extraRows) :
    let run := native (ctx := ctx) execution bounds
    let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
    let original := WriteGeneratedByteClients.supervisor run routed (last ctx) data hint ctx.header packets bank
    let core := HostLocalCore.localWitness (hostWitness original)
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith bus = (cpuStateRows core).map TypedInteraction.raw ∧
      ∀ typed, (ByteFunding.replace ctx full typed).interactionsWith bus = (cpuStateRows core).map TypedInteraction.raw := by
  intro run bank original core initial ordered spatial event full
  have reg := observer_registered ctx
  have kept := (cpuState_retained ctx).compiled (native_registered ctx)
    run.1 routed data hint packets initial block added roles extraRows
  have old := fundedWitness_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared bus reg
    (ne_of_apply_ne RawChannel.name (by decide))
  have baseLedger := public_original_ledger original suffix prepared.registered bus (original_registered ctx)
    (ne_of_apply_ne RawChannel.name (by decide)) (of_decide_eq_true rfl) (by decide)
  have interface := GroundingResources.sourceInterface (p := SP1Prime) ctx.source.host.io.hints
    (FinalMemoryChecks.checkTables ctx.target.sail.memorySnapshot)
  have coreLedger := (HostLocalCore.localWitness_state (hostWitness original) (HostHintReadLocal.auxiliaryInterface interface)).trans
    (host_core_ledger original bus (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels]))
  have raw := (typedEnsembleInteractionsWith_raw core Channels.stateChannel).symm.trans
    (congrArg (List.map TypedInteraction.raw) (LocalCore.state_interactions core))
  have actual : full.interactionsWith bus = (cpuStateRows core).map TypedInteraction.raw :=
    kept.trans (old.trans (baseLedger.trans (coreLedger.symm.trans raw)))
  exact ⟨actual,fun typed => (ByteFunding.other_ledger ctx full typed bus (ne_of_apply_ne RawChannel.name (by decide))).trans actual⟩

end SP1Clean.Export.NativeShard.SpatialReads
