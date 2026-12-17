module

import SP1Clean.Export.MixedCpuStateRows
public import SP1Clean.Export.SpatialByteFunding
public import SP1Clean.Export.SpatialRetainedLedgers
public import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Soundness.LocalCoreState

/-! # Physical CPU State edges on the spatial shard

The verifier closes the chronological chain, and the instruction, StateBump, checkpoint
and ECALL tables supply its interior. Every disabled row keeps its two physical sites.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteSourceRegistry WriteProbe SnapshotMemoryEnsemble

private theorem outside (c : Component SP1Field) (quiet : "SP1State" ∉ c.circuit.channels.map RawChannel.name) :
    Channels.stateChannel.toRaw ∉ c.circuit.channels := fun member => quiet (List.mem_map_of_mem member)

/-- Each replaced or added spatial component is silent on CPU State. -/
theorem cpuState_retained (ctx : InstalledAssembly.Context) : RetainedLedger ctx Channels.stateChannel.toRaw where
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
    Channels.stateChannel.toRaw ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
  apply (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables_channels _
    (List.mem_of_getElem? (stateBump_at ctx.image ctx.source ctx.target ctx.rebasedHintQueue))
  repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem observer_registered (ctx : InstalledAssembly.Context) : Channels.stateChannel.toRaw ∈ (observer ctx).channels := by
  apply List.mem_append_left
  change Channels.stateChannel.toRaw ∈ WriteObservationAssembly.channels ++ (withSources ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels
  rw [channels_eq]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (original_registered ctx))

/-- All signed and disabled CPU State occurrences of a physical local core, in ledger order.
The legacy checkpoint contributes a full pair for each of its physical rows. -/
@[expose] noncomputable def cpuStateRows {image : ProgramImage} {s : ExecutionSnapshot}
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

private theorem native_registered (ctx : InstalledAssembly.Context) : Channels.stateChannel.toRaw ∈ (NativeShard.assembly ctx).channels :=
  List.mem_append_left _ (List.mem_append_left _ (observer_registered ctx))

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly OrderedGaps.withSnapshots
  ProgramCounterInstallation.compile CumulativeInstallation.compile fundedWitness install

private theorem pair_count {α : Type*} (rows : List α) (gate : α → SP1Field) (edge : α → StateMsg SP1Field × StateMsg SP1Field) :
    (rows.flatMap (fun r => statePairInteractions (gate r) (edge r))).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    change 2 + 2 * rs.length = 2 * (rs.length + 1)
    omega

/-- A boundary pair and two sites per physical CPU row, including selectors equal to zero. -/
theorem cpuStateRows_count {image : ProgramImage} {s : ExecutionSnapshot}
    (w : EnsembleWitness (LocalCore.ensemble (p := SP1Prime) image s)) :
    (cpuStateRows w).length = 2 + 2 * ((LocalCore.instructionRows w).length + (LocalCore.systemTable w 1).length +
      (LocalCore.systemTable w 2).length + (LocalCore.systemTable w 3).length) := by
  unfold cpuStateRows
  simp only [List.length_append,pair_count]
  change 2 + 2 * _ + 2 * _ + 2 * _ + 2 * _ = _
  unfold Table.length
  omega

/-- The actual verifier and 123 physical tables retain the projected generated CPU edges
in order, including their gate values, message fields, and all padding. -/
theorem compiled_cpu_state_geometry (block added : List (Table SP1Field)) (roles extraRows) :
    let run := execution.1.mono bounds
    let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
    let original := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
    let core := HostLocalCore.localWitness (hostWitness original)
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith Channels.stateChannel.toRaw = (cpuStateRows core).map TypedInteraction.raw ∧
      ∀ typed, (ByteFunding.replace ctx full typed).interactionsWith Channels.stateChannel.toRaw = (cpuStateRows core).map TypedInteraction.raw := by
  intro run bank original core initial ordered spatial event full
  have reg := observer_registered ctx
  have kept := (cpuState_retained ctx).compiled (native_registered ctx)
    run.1 routed data hint packets initial block added roles extraRows
  have old := fundedWitness_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared Channels.stateChannel.toRaw reg
    (ne_of_apply_ne RawChannel.name (by decide))
  have baseLedger := public_original_ledger original suffix prepared.registered Channels.stateChannel.toRaw (original_registered ctx)
    (ne_of_apply_ne RawChannel.name (by decide)) (of_decide_eq_true rfl) (by decide)
  have interface := GroundingResources.sourceInterface (p := SP1Prime) ctx.source.host.io.hints
    (FinalMemoryChecks.checkTables ctx.target.sail.memorySnapshot)
  have coreLedger := (HostLocalCore.localWitness_state (hostWitness original) (HostHintReadLocal.auxiliaryInterface interface)).trans
    (host_core_ledger original Channels.stateChannel.toRaw (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels]))
  have raw := (typedEnsembleInteractionsWith_raw core Channels.stateChannel).symm.trans
    (congrArg (List.map TypedInteraction.raw) (LocalCore.state_interactions core))
  have actual : full.interactionsWith Channels.stateChannel.toRaw = (cpuStateRows core).map TypedInteraction.raw :=
    kept.trans (old.trans (baseLedger.trans (coreLedger.symm.trans raw)))
  exact ⟨actual,fun typed => (ByteFunding.other_ledger ctx full typed Channels.stateChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide))).trans actual⟩

/-- The preset funds every original CPU State occurrence, including separate power-of-two
instruction and normalization buckets and the optional physical checkpoint row. -/
theorem compiled_cpu_state_capacity (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (block added : List (Table SP1Field)) (roles extraRows) :
    let run := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    (full.interactionsWith Channels.stateChannel.toRaw).length ≤ 6 * 2^21 + 4 ∧
      ∀ typed, ((ByteFunding.replace ctx full typed).interactionsWith Channels.stateChannel.toRaw).length < SP1Prime := by
  intro run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let original := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  let core := HostLocalCore.localWitness (hostWitness original)
  have arrays := MixedCpuState.system_cells run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have fetch := MixedCpuState.fetcher_height run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have sys := WriteMixedControlTables.heights run routed data
  have bump := (congrArg List.length arrays.1).trans sys.1
  have halt := (congrArg List.length arrays.2.1).trans sys.2
  have bound := execution.1.1.work.1.trans (show ctx.limits.events ≤ 2^21 from preset.1)
  obtain ⟨_,found,len⟩ := admissibleExecution_routeMixedRows run.1
  cases Option.some.inj (found.symm.trans routed)
  have bumpCount := MixedBumpInput.stateRows_length_le (mixed.map MixedCompiledRow.bumpInput)
  simp only [List.length_map,len] at bumpCount
  have bumpBound := WitnessGeneration.demandHeight_le_pow (bumpCount.trans bound)
  change (LocalCore.systemTable core 1).length = _ at bump
  change (LocalCore.systemTable core 2).length = _ at halt
  have small : (LocalCore.systemTable core 2).length ≤ 1 := by rw [halt]; split <;> decide
  change (LocalCore.instructionRows core).length + (LocalCore.systemTable core 3).length ≤ _ at fetch
  have geometry := compiled_cpu_state_geometry (ctx := ctx) execution bounds routed data hint packets prepared block added roles extraRows
  have total : (cpuStateRows core).length ≤ 6 * 2^21 + 4 := by
    rw [cpuStateRows_count,bump]
    omega
  constructor
  · rw [geometry.1,List.length_map]
    exact total
  · intro typed
    rw [geometry.2 typed,List.length_map]
    exact total.trans_lt (lt_trans (by decide : 6 * 2^21 + 4 < 2^25) pow25_lt_sp1Prime)

end SP1Clean.Export.NativeShard.SpatialReads
