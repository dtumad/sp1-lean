module

import SP1Clean.Export.WriteAllocationSource
public import SP1Clean.Export.WriteHintRecordOrigins
import SP1Clean.Export.WriteObservationByte
public import SP1Clean.Export.WritePhysicalCuts

/-! # Physical channel evidence for the original CPU and Memory replay -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

private abbrev registry {e : Ensemble SP1Field SP1PublicIO} (_ : EnsembleWitness e) := e.channels

private theorem host_registered (w : EnsembleWitness (base image source target final)) {ch : RawChannel SP1Field}
    (reg : ch ∈ registry (hostWitness w)) : ch ∈ registry w := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ reg))

/-- An original CPU base protocol remains registered throughout the host and snapshot extensions. -/
theorem core_registered (w : EnsembleWitness (base image source target final)) {ch : RawChannel SP1Field}
    (core : ch ∈ (LocalCore.baseEnsemble image source).channels) : ch ∈ registry w := by
  apply host_registered w
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ core))))

private abbrev sourceCheck {e : Ensemble SP1Field SP1PublicIO}
    (_ : EnsembleWitness ((LocalSourceBoundary.checker image source).install e)) : RawChannel SP1Field :=
  (LocalSourceBoundary.checker image source).channel e

/-- The exact physical protocols used for CPU chronology, HINT words and Memory paths. -/
def replayChannels (w : EnsembleWitness (assembly image source target final)) : List (RawChannel SP1Field) :=
  sourceCheck (image := image) (source := source) (hostWitness (supervisor (observed w))) ::
    [stateChannel.toRaw, byteChannel.toRaw, HostCallChip.channel.toRaw, HintReadWordChip.stateChannel.toRaw,
     HostHintQueue.wordChannel.toRaw] ++ memoryChannel.toRaw :: programChannel.toRaw ::
    (OrderedBoundary.channel SnapshotMemoryEnsemble.channelName).toRaw ::
    (OrderedBoundary.channel OrderedFinalProvider.channelName).toRaw :: SnapshotMemoryEnsemble.membershipChannels source.sail.memorySnapshot

/-- Both externally supplied ledgers are separate from the protocols used by replay. -/
theorem replayChannels_internal (w : EnsembleWitness (assembly image source target final)) {ch : RawChannel SP1Field}
    (member : ch ∈ replayChannels w) : ch ≠ CommitmentDeclaration.channel.toRaw ∧ ch ≠ WriteProbe.versionChannel.toRaw := by
  simp only [replayChannels,SnapshotMemoryEnsemble.membershipChannels,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨ne_of_apply_ne RawChannel.arity (by change 1 ≠ _; decide),ne_of_apply_ne RawChannel.arity (by change 1 ≠ _; decide)⟩
  all_goals try unfold MemorySnapshot.registerTable
  all_goals exact ⟨ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl),ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)⟩

/-- Each registered replay protocol has a balanced physical ledger on the input observer. -/
@[expose] def ReplayFunding (w : EnsembleWitness (assembly image source target final)) : Prop :=
  ∀ ch ∈ replayChannels w, ch ∈ (assembly image source target final).channels → w.BalancedChannel ch

private theorem ReplayFunding.of_open {w : EnsembleWitness (assembly image source target final)} (fit : w.InteractionsFit .logUp)
    (raw : ExternalSourcesOpen w) : ReplayFunding w :=
  fun ch used registered => raw.channel fit ch registered (replayChannels_internal w used).1 (replayChannels_internal w used).2

private theorem funded_observed {w : EnsembleWitness (assembly image source target final)} (paid : ReplayFunding w)
    (ch : RawChannel SP1Field) (used : ch ∈ replayChannels w) (registered : ch ∈ registry (observed w))
    (quiet : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name]) :
    (observed w).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel,observed_ledger w ch registered quiet]
  exact paid ch used (List.mem_append_left _ registered)

private theorem host_assertion (w : EnsembleWitness (assembly image source target final))
    (funded : ReplayFunding w) (ch : RawChannel SP1Field) (used : ch ∈ replayChannels w)
    (reg : ch ∈ registry (hostWitness (supervisor (observed w)))) (width : ch.arity = 1) :
    (hostWitness (supervisor (observed w))).BalancedChannel ch := by
  let old := supervisor (observed w)
  let memory := HostObserved.baseWitness old
  let boundary := HostFinalMemory.baseWitness memory
  have ne {other : RawChannel SP1Field} (wrong : other.arity ≠ 1) : ch ≠ other := fun same => wrong (same ▸ width)
  have bReg : ch ∈ registry boundary := List.mem_append_left _ reg
  have fmReg : ch ∈ registry memory := List.mem_append_left _ bReg
  have obs := HostObserved.baseWitness_interactions old ch fmReg (ne (by decide)) (ne (by decide))
  have fm := HostFinalMemory.baseWitness_silent_interactions memory ch bReg (ne (by decide)) (ne (by decide)) (ne (by decide))
  have quiet : ch ∉ (HostHintQueueBoundary.boundary source final target.host).circuit.channels := by
    have absent : 1 ∉ (HostHintQueueBoundary.boundaryChannels (p := SP1Prime)).map RawChannel.arity := of_decide_eq_true rfl
    exact fun used => absent (width ▸ List.mem_map_of_mem (f := RawChannel.arity) (HostHintQueueBoundary.boundary_channels_subset source final target.host used))
  have host := HostHintQueueBoundary.projected_silent_interactions boundary ch reg quiet
  have registered := host_registered old reg
  change BalancedInteractions _
  rw [host,fm,obs]
  exact (prior_assertion_ledger w ch registered width).symm ▸
    funded ch used (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ registered)))

private theorem supervisor_ledger_of_silence (w : EnsembleWitness (assembly image source target final)) (ch : RawChannel SP1Field)
    (reg : ch ∈ registry (supervisor (observed w))) (original : ch ≠ WriteProbe.readbackChannel.toRaw)
    (verifier : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name])
    (quiet : ch.name ∉ (tables source target).flatMap (fun c => c.circuit.channels.map RawChannel.name)) :
    (supervisor (observed w)).interactionsWith ch = w.interactionsWith ch :=
  (unchanged_ledger _ ch original quiet).symm.trans
    (observed_ledger w ch (List.mem_append_right _ (List.mem_cons_of_mem _ reg)) verifier)

/-- Raw native balance restricts exactly to the registered original supervisor channels
whose ledgers contain no newly installed source or verifier occurrences. -/
theorem supervisor_balance_of_silence (w : EnsembleWitness (assembly image source target final))
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) (ch : RawChannel SP1Field)
    (reg : ch ∈ registry (supervisor (observed w))) (original : ch ≠ WriteProbe.readbackChannel.toRaw)
    (verifier : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name])
    (quiet : ch.name ∉ (tables source target).flatMap (fun c => c.circuit.channels.map RawChannel.name))
    (internal : ch ≠ CommitmentDeclaration.channel.toRaw := by apply ne_of_apply_ne RawChannel.name; exact of_decide_eq_true rfl) :
    (supervisor (observed w)).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel,supervisor_ledger_of_silence w ch reg original verifier quiet]
  have prior : ch ∈ (withSources image source target final).channels := List.mem_cons_of_mem _ reg
  have version : ch ≠ WriteProbe.versionChannel.toRaw := by
    rintro rfl
    exact protocol_fresh image source target final _ List.mem_cons_self prior
  exact raw.channel fit ch (List.mem_append_left _ (List.mem_append_right _ prior)) internal version

private theorem funded_supervisor {w : EnsembleWitness (assembly image source target final)} (paid : ReplayFunding w)
    (ch : RawChannel SP1Field) (used : ch ∈ replayChannels w) (reg : ch ∈ registry (supervisor (observed w)))
    (original : ch ≠ WriteProbe.readbackChannel.toRaw)
    (verifier : ch.name ∉ [(WriteEffects.cursorChannel (p := SP1Prime)).name,(WriteEffects.closeChannel (p := SP1Prime)).name])
    (quiet : ch.name ∉ (tables source target).flatMap (fun c => c.circuit.channels.map RawChannel.name)) :
    (supervisor (observed w)).BalancedChannel ch := by
  rw [EnsembleWitness.BalancedChannel,supervisor_ledger_of_silence w ch reg original verifier quiet]
  exact paid ch used (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ reg)))

private theorem replay_core_balances (w : EnsembleWitness (assembly image source target final))
    (paid : ReplayFunding w) (ch : RawChannel SP1Field)
    (member : ch ∈ memoryChannel.toRaw :: programChannel.toRaw :: (OrderedBoundary.channel SnapshotMemoryEnsemble.channelName).toRaw ::
      (OrderedBoundary.channel OrderedFinalProvider.channelName).toRaw :: SnapshotMemoryEnsemble.membershipChannels source.sail.memorySnapshot) :
    (supervisor (observed w)).BalancedChannel ch := by
  have used : ch ∈ replayChannels w := List.mem_cons_of_mem _ (List.mem_append_right _ member)
  simp only [SnapshotMemoryEnsemble.membershipChannels,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    apply funded_supervisor paid _ used (core_registered _ (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels]))
    all_goals try unfold MemorySnapshot.registerTable
    · exact fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq)
    · exact of_decide_eq_true rfl
    · exact of_decide_eq_true rfl

private theorem replay_hint_cursor (w : EnsembleWitness (assembly image source target final))
    (paid : ReplayFunding w) :
    (supervisor (observed w)).BalancedChannel HintReadWordChip.stateChannel.toRaw := by
  have old : HintReadWordChip.stateChannel.toRaw ∈ (base image source target final).channels := by
    apply host_registered (supervisor (observed w))
    apply List.mem_append_left
    simp [HostLocalCore.baseEnsemble,HostLocalCore.registry]
  apply funded_supervisor paid _ (by simp [replayChannels]) old
  · exact fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq)
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl

/-- The native verifier supplies CPU chronology from the true State and source-check
ledgers and Byte guarantees inherited from the larger verifier and physical inventory. -/
private theorem replay_cpu_ordering (w : EnsembleWitness (assembly image source target final)) (ok : w.Constraints)
    (paid : ReplayFunding w) (byte : (observed w).BalancedChannel byteChannel.toRaw) :
    LocalCore.OrderingChannels (HostFinalMemory.coreWitness (HostObserved.baseWitness (supervisor (observed w)))) := by
  let old := supervisor (observed w)
  let host := hostWitness old
  have bytes (i : Interaction SP1Field) (member : i ∈ host.interactionsWith byteChannel.toRaw) (data : ProverData SP1Field) : i.Guarantees data :=
    supervisor_byte_interaction (observed w) ((observed_constraints w).mp ok) byte i
      ((host_core_ledger old byteChannel.toRaw (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])) ▸ member) data
  apply HostLocalCore.orderingChannels_of_guarantees host (HostHintReadLocal.auxiliaryInterface (GroundingResources.appendInterface (FinalMemoryChecks.checkTables target.sail.memorySnapshot) (HostHintReadLocal.source_interface source.host.io.hints)))
  · rw [EnsembleWitness.verifierChannelGuarantees_iff_forall]
    exact fun i member => bytes i (EnsembleWitness.mem_interactionsWith.mpr (Or.inl member)) _
  · intro t mt
    rw [t.channelGuarantees_iff_forall]
    exact fun i member => bytes i (EnsembleWitness.mem_interactionsWith.mpr (Or.inr ⟨t,mt,member⟩)) _
  · exact host_assertion w paid _ List.mem_cons_self (List.mem_append_right _ (List.mem_singleton_self _)) rfl
  · have core : stateChannel.toRaw ∈ (LocalCore.baseEnsemble (p := SP1Prime) image source).channels := by simp [LocalCore.baseEnsemble,sp1Ensemble_channels]
    change BalancedInteractions (host.interactionsWith stateChannel.toRaw)
    rw [host_core_ledger old _ core]
    exact funded_supervisor paid _ (by simp [replayChannels]) (core_registered old core) (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "SP1State") eq))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- The complete set of observed channel facts used by the eight-handler CPU and Memory
grounding. The original supervisor retains its own tables and canonical prover data. -/
structure ReplayInputs (w : EnsembleWitness (assembly image source target final)) : Prop where
  /-- The actual projected supervisor satisfies every original constraint. -/
  checked : (supervisor (observed w)).Constraints
  /-- Source, State and global Byte guarantees for the underlying CPU. -/
  cpu : LocalCore.OrderingChannels (HostFinalMemory.coreWitness (HostObserved.baseWitness (supervisor (observed w))))
  /-- All eight receivers balance the signed physical HostCall ledger. -/
  calls : BalancedInteractions ((supervisor (observed w)).interactionsWith HostCallChip.channel.toRaw ++
    ((packetSlot image source target final).table (observed w)).interactionsWith HostCallChip.channel.toRaw)
  /-- The physical eighth receiver satisfies its own row constraints. -/
  packet : ((packetSlot image source target final).table (observed w)).Constraints
  /-- The complete original HINT_READ cursor ledger balances. -/
  cursor : (supervisor (observed w)).BalancedChannel HintReadWordChip.stateChannel.toRaw
  /-- Both original word tables read authentic old or freshly allocated words. -/
  words : ∀ last, (WriteSourceRegistry.raw (supervisor (observed w)) (.host (.word last))).ChannelGuarantees HostHintQueue.wordChannel.toRaw
  /-- Every Byte lookup by one of the two original word tables has its provider. -/
  bytes : ∀ last, (WriteSourceRegistry.raw (supervisor (observed w)) (.host (.word last))).ChannelGuarantees byteChannel.toRaw
  /-- Original CPU, refresh and boundary Memory occurrences balance. -/
  memory : (supervisor (observed w)).BalancedChannel memoryChannel.toRaw
  /-- Fetches have their installed Program source. -/
  program : (supervisor (observed w)).BalancedChannel programChannel.toRaw
  /-- Every fixed source membership and both Memory order channels balance. -/
  boundaries : ∀ ch ∈ (OrderedBoundary.channel SnapshotMemoryEnsemble.channelName).toRaw ::
    (OrderedBoundary.channel OrderedFinalProvider.channelName).toRaw :: SnapshotMemoryEnsemble.membershipChannels source.sail.memorySnapshot,
    (supervisor (observed w)).BalancedChannel ch

/-- The physical CPU and HINT replay uses only its twelve original protocols. -/
theorem native_replay_inputs_of_channels (w : EnsembleWitness (assembly image source target final))
    (ok : w.Constraints) (paid : ReplayFunding w) : ReplayInputs w := by
  have checked := (observed_constraints w).mp ok
  have bytes := funded_observed paid byteChannel.toRaw (by simp [replayChannels])
    (List.mem_append_right _ (List.mem_cons_of_mem _ (core_registered (supervisor (observed w))
      (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])))) (of_decide_eq_true rfl)
  let z := packetSlot image source target final
  have calls := funded_observed paid HostCallChip.channel.toRaw (by simp [replayChannels])
    ((preprocessing image source target final).tables_channels _ (z.component_eq ▸ List.getElem_mem z.index.isLt)
      (show HostCallChip.channel.toRaw ∈ WritePacket.component.circuit.channels from List.mem_cons_self)) (of_decide_eq_true rfl)
  change BalancedInteractions ((observed w).interactionsWith HostCallChip.channel.toRaw) at calls
  rw [hostCall_ledger] at calls
  have words := funded_observed paid HostHintQueue.wordChannel.toRaw (by simp [replayChannels]) (immutable_registered _ (Or.inr rfl)) (of_decide_eq_true rfl)
  exact ⟨supervisor_constraints _ checked,replay_cpu_ordering w ok paid bytes,calls,z.table_constraints _ checked,
    replay_hint_cursor w paid,hint_word_data _ checked words,hint_word_bytes _ checked bytes,
    replay_core_balances w paid _ List.mem_cons_self,replay_core_balances w paid _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun ch m => replay_core_balances w paid ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))⟩

/-- The native installation discharges every grounding input directly from physical acceptance. -/
theorem native_replay_inputs (w : EnsembleWitness (assembly image source target final)) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (paid : ExternalSourcesOpen w) : ReplayInputs w :=
  native_replay_inputs_of_channels w ok (.of_open fit paid)

/-- The complete original CPU and HINT read inventories of this physical witness, including
refresh edges at their actual positions in the per-location Memory replay. -/
@[expose] noncomputable def replayEntries (w : EnsembleWitness (assembly image source target final)) (aligned : List (RowFacts SP1Prime)) :=
  let old := supervisor (observed w)
  let core := HostFinalMemory.coreWitness (HostObserved.baseWitness old)
  let boundary := HostFinalMemory.baseWitness (HostObserved.baseWitness old)
  let words := TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view (HostHintReadLocal.wordTables (hostWitness old))
  let additional := ((LocalCore.executionRows core).flatMap (HostHintReadCPU.wordsAt boundary.data words)).map HostHintReadCPU.touch
  MemoryRecordChain.pairs aligned additional (LocalCore.memoryRefreshes core)

/-- All possible observed read-backs use one physical row alignment and one exhaustive,
chronological and source-authenticated Memory chain per location. -/
theorem ReplayInputs.cut_histories {w : EnsembleWitness (assembly image source target final)} (evidence : ReplayInputs w) :
    let old := supervisor (observed w)
    let core := HostFinalMemory.coreWitness (HostObserved.baseWitness old)
    let boundary := HostFinalMemory.baseWitness (HostObserved.baseWitness old)
    ∃ aligned, List.Forall₂ NativeCore.AlignedFacts aligned ((LocalCore.executionRows core).map (NativeCore.ExecutionRow.facts boundary.data)) ∧
      ∀ loc, CutHistory (MemoryRecordChain.atLocation loc (replayEntries w aligned)) (LocalCore.memoryInitialFrontier core loc)
        (LocalCore.memoryFinalFrontier core loc) (locContent source.sail.realize loc) (QueryAt (WriteSourceRegistry.raw old) loc) := by
  let old := supervisor (observed w)
  let core := HostFinalMemory.coreWitness (HostObserved.baseWitness old)
  have valid := (LocalCore.public_contract_of_byte core evidence.cpu.sourceChecks evidence.cpu.verifierByte).2.1.1.1
  let z := packetSlot image source target final
  exact physical_cut_values valid old evidence.checked (z.table (observed w)) (z.table_component _) evidence.packet evidence.calls evidence.cursor
    evidence.words evidence.bytes evidence.cpu evidence.memory evidence.program evidence.boundaries

end SP1Clean.Export.WriteObservationAssembly
