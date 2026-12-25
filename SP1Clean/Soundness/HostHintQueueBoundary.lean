module

public import SP1Clean.Native.Operations.HostBoundary
public import SP1Clean.Soundness.HostHintReadLocalQueue
public import SP1Clean.Soundness.HostCommitEnsemble
public import SP1Clean.Soundness.HaltPadding
public import SP1Clean.Soundness.HostResourceExtension

/-! # Installing queue and commitment-bank boundaries in the local verifier

The witness retains every physical instruction, handler, and resource table. Its verifier runs
queue, bank, and terminal boundaries exactly once. Projection removes those verifier emissions
without adding a table or changing canonical data; only channels unused by the boundary retain
balance. Queue ordering accounts explicitly for the verifier's two endpoint occurrences.
The final cursor, outgoing bank words, and optional exit are instance parameters. Other fields of
`bankFinal` remain unused. Active HALT uses the syscall handler; the legacy table is padding only.
Complete outgoing snapshot agreement and dynamic allocation history remain separate proofs.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.HostHintQueueBoundary

open Circuit Air.Flat Semantics HostHintQueue HostHintReadLocal HostHintReadHandoff

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

abbrev boundary (source : ExecutionSnapshot) (final : State (ZMod p)) (bankFinal : HostState) :=
  SP1Clean.HostBoundary.closed source.host.io.hints final
    (fun deferred => HostCommitEnsemble.sourceValues deferred source.host)
    (fun deferred => HostCommitEnsemble.sourceValues deferred bankFinal)
    source.host.exitCode bankFinal.exitCode

/-- Protocol channels used by the verifier endpoints, independent of their values. -/
abbrev boundaryChannels : List (RawChannel (ZMod p)) :=
  [stateChannel.toRaw, (HostCommitChip.stateChannel false).toRaw,
    (HostCommitChip.stateChannel true).toRaw, HostExitBoundary.channel.toRaw]

/-- Registration is a property of the static channel inventory, not of a witness. -/
abbrev BoundaryRegistered (image : ProgramImage) (source : ExecutionSnapshot)
    (channels : List (RawChannel (ZMod p))) : Prop :=
  boundaryChannels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)

omit [Fact (2 ^ 25 < p)] in
/-- The verifier emits only on the four registered host endpoint protocols. -/
theorem boundary_channels_subset (source : ExecutionSnapshot) (final : State (ZMod p)) (bankFinal : HostState) :
    (boundary source final bankFinal).circuit.channels ⊆ boundaryChannels := by
  intro channel used
  simp only [boundary, HostBoundary.closed, HostBoundary.circuit, circuit_norm,
    boundaryChannels, List.mem_cons, List.not_mem_nil, or_false] at used ⊢
  tauto

/-- The legacy HALT position is unchanged by replacing ECALL or appending resources. -/
@[expose] def haltSlot (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) :
    TableSlot (HostLocalCore.tables image source auxiliary) HaltChip.component where
  index := ⟨57, by rw [HostLocalCore.tables_length]; omega⟩
  component_eq := by
    rw [HostLocalCore.core_component image source auxiliary ⟨57, by decide⟩, ite_eq_right (by decide)]
    rfl

private theorem installation_registered (image : ProgramImage) (source : ExecutionSnapshot)
    (final : State (ZMod p)) (bankFinal : HostState)
    (others : List (HostLocalHandoff.Receiver (p := p))) (resources : List (Component (ZMod p)))
    (channels : List (RawChannel (ZMod p))) (names channelNames tableChannels)
    (registered : BoundaryRegistered image source channels) :
    (boundary source final bankFinal).circuit.channels ⊆
      (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels).channels :=
  fun _ used => List.mem_append_left _ (registered (boundary_channels_subset source final bankFinal used))

@[expose] def ensemble (image : ProgramImage) (source : ExecutionSnapshot) (final : State (ZMod p)) (bankFinal : HostState)
    (others : List (HostLocalHandoff.Receiver (p := p))) (resources : List (Component (ZMod p)))
    (channels : List (RawChannel (ZMod p)))
    (names : ((HostLocalCore.tables image source
      ((receiver :: others).map (·.component) ++ (wordResources ++ resources))).map (·.circuit.name)).Nodup)
  (channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup)
  (tableChannels : ∀ component ∈ ((receiver :: others).map (·.component) ++ (wordResources ++ resources)),
    component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels))
  (boundaryChannels : BoundaryRegistered image source channels) :
    Ensemble (ZMod p) SP1PublicIO :=
  HaltPadding.install
    ((boundary source final bankFinal).install (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels)
      (by exact installation_registered image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (haltSlot image source _)

/-- The source-backed host witness with an arbitrary registered resource suffix. -/
abbrev SourceWitness (image : ProgramImage) (source : ExecutionSnapshot) (final : State (ZMod p))
    (bankFinal : HostState) (extra : List (Component (ZMod p))) (channels : List (RawChannel (ZMod p)))
    (names : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available (sourceResources source.host.io.hints))
    [registry : HostFinalMemory.Registration image source extra HostCallReceivers.available
      (sourceResources source.host.io.hints) channels] :=
  EnsembleWitness (ensemble image source final bankFinal HostCallReceivers.available
    (sourceResources source.host.io.hints ++ extra) channels names registry.unique registry.tables registry.boundary)

variable {image : ProgramImage} {source : ExecutionSnapshot} {final : State (ZMod p)} {bankFinal : HostState}
  {others : List (HostLocalHandoff.Receiver (p := p))} {resources : List (Component (ZMod p))}
  {channels : List (RawChannel (ZMod p))}
  {names : ((HostLocalCore.tables image source
    ((receiver :: others).map (·.component) ++ (wordResources ++ resources))).map (·.circuit.name)).Nodup}
  {channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup}
  {tableChannels : ∀ component ∈ ((receiver :: others).map (·.component) ++ (wordResources ++ resources)),
    component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}
  {boundaryChannels : BoundaryRegistered image source channels}

/-- Erase only the legacy zero-selector assertion; every physical row and channel survives. -/
@[expose] def underlying (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    EnsembleWitness ((boundary source final bankFinal).install
      (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels)
      (by exact installation_registered image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :=
  HaltPadding.project witness

private theorem underlying_data
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    (underlying witness).data = witness.data := HaltPadding.project_data witness

/-- Retain the physical inventory while removing the installed verifier boundary. -/
@[expose] def projected (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    EnsembleWitness (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels) :=
  (boundary source final bankFinal).project (underlying witness)

@[simp] theorem projected_data
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    (projected witness).data = witness.data := by
  exact ((boundary source final bankFinal).project_data (underlying witness)).trans (underlying_data witness)

@[simp] theorem projected_publicInput
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    (projected witness).publicInput = witness.publicInput := by
  exact ((boundary source final bankFinal).project_publicInput (underlying witness)).trans
    (HaltPadding.project_publicInput witness)

/-- The queue endpoint and HALT wrapper retain the original physical cells in every slot. -/
theorem projected_rows
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    (projected witness).tables.map Table.table = witness.tables.map Table.table :=
  HaltPadding.project_rows witness

/-- Physical tables following the padding-only slot are unchanged; no verifier table is appended. -/
theorem projected_drop
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (count : ℕ) (after : 57 < count) :
    (projected witness).tables.drop count = witness.tables.drop count :=
  HaltPadding.drop_tables witness count after

/-- Neither installing the endpoint verifier nor replacing the earlier HALT
slot changes a single table of the host registry. -/
theorem projected_auxiliaryTables
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    HostLocalCore.auxiliaryTables (projected witness) =
      witness.tables.drop (ProtectedLocalCore.tables (p := p) image source).length := by
  rw [HostLocalCore.auxiliaryTables_eq]
  exact projected_drop witness _ (by rw [ProtectedLocalCore.tables_length]; decide)

/-- Channels whose producers lie outside the host proof view: the final-memory receipts consumed
by appended target validators, the commitment declarations pulled by COMMIT handlers from the
verifier-owned statement provider, and the ordinary receipts and observation links whose producers
are installed above the host inventory. The host grounding proofs assume no balance on them; the target
comparison (`HostFinalMemory.checkFinal_of_channels`) and statement authentication
(`CommitmentEnsemble.declared_member`) use their balance, which complete acceptance supplies. -/
@[expose] def hiddenChannels : List (RawChannel (ZMod p)) :=
  HostFinalMemory.receiptChannels ++ HostFinalMemory.externalChannels

/-- Balance on every registered channel except the hidden ones: the host grounding premise. -/
@[expose] def Balanced (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    Prop :=
  ∀ channel ∈ (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels).channels,
    channel ∉ hiddenChannels (p := p) → witness.BalancedChannel channel

/-- Complete balance in particular gives the host grounding premise. -/
theorem Balanced.of_balancedChannels
    {witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)}
    (balanced : witness.BalancedChannels) : Balanced witness :=
  fun channel member _ => balanced channel member

omit [Fact (2 ^ 25 < p)] in
/-- Verifier assertions carry one field element. Every hidden protocol carries a larger message. -/
private theorem verifier_visible (stem : String) (ens : Ensemble (ZMod p) SP1PublicIO) :
    VerifierChannel.channel stem ens ∉ hiddenChannels (p := p) := by
  have absent : 1 ∉ (hiddenChannels (p := p)).map RawChannel.arity := of_decide_eq_true rfl
  exact fun member => absent (List.mem_map_of_mem (f := RawChannel.arity) member)

theorem projected_constraints
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (constraints : witness.Constraints) : (projected witness).Constraints :=
  ((boundary source final bankFinal).project_constraints (underlying witness)).mp
    (HaltPadding.constraints witness constraints)

/-- A protocol unused by the queue/bank verifier keeps its entire signed physical ledger
when the padding wrapper and the boundary verifier are projected away. -/
theorem projected_silent_interactions
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (channel : RawChannel (ZMod p))
    (registered : channel ∈ (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels).channels)
    (silent : channel ∉ (boundary source final bankFinal).circuit.channels) :
    (projected witness).interactionsWith channel = witness.interactionsWith channel :=
  ((boundary source final bankFinal).project_silent_interactions (underlying witness) channel registered silent).trans
    (HaltPadding.interactions witness channel)

/-- Only channels without boundary emissions retain balance under physical projection. -/
theorem projected_balancedChannel
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) (channel : RawChannel (ZMod p))
    (registered : channel ∈ (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels).channels)
    (silent : channel ∉ (boundary source final bankFinal).circuit.channels)
    (visible : channel ∉ hiddenChannels (p := p)) :
    (projected witness).BalancedChannel channel :=
  (boundary source final bankFinal).project_balancedChannel (underlying witness) channel registered silent
    (HaltPadding.balancedChannel witness channel
      (balanced channel (List.mem_append_left _ registered) visible))

/-- The original assertion channel that enforces the incoming queue length, bank endpoints
and halt compatibility. Its ledger can be transported through a larger physical installation. -/
@[expose] def assertionChannel (_ : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    RawChannel (ZMod p) :=
  (boundary source final bankFinal).channel (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels)

/-- This assertion channel is actually registered by the original boundary verifier. -/
theorem assertionChannel_registered
    (w : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels)) :
    assertionChannel w ∈ (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels).channels := by
  simp [assertionChannel,ensemble,HaltPadding.install,Ensemble.replaceComponent,ClosedVerifier.install]

/-- The original boundary checks require only their dedicated assertion-channel balance. -/
theorem checks_of_assertionChannel
    (w : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (paid : w.BalancedChannel (assertionChannel w)) : (boundary source final bankFinal).Checks w.data := by
  have checked := ((boundary source final bankFinal).check_balanced_iff (underlying w)).mp (HaltPadding.balancedChannel w _ paid)
  simpa only [underlying_data] using checked

/-- Boundary assertions follow from their fresh check channel, not physical row constraints. -/
theorem boundary_checks
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) : (boundary source final bankFinal).Checks witness.data := by
  exact checks_of_assertionChannel witness (balanced _ (assertionChannel_registered witness) (verifier_visible _ _))

theorem source_binding
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) :
    (SP1Clean.HostHintQueueBoundary.initial (p := p) source.host.io.hints).Binds
      (HintQueue.ofList source.host.io.hints).1 source.host.io.hints := by
  apply SP1Clean.HostHintQueueBoundary.initial_binds
  have raw := boundary_checks witness balanced
  unfold ClosedVerifier.Checks ClosedVerifier.operations at raw
  rw [HostBoundary.closed_main] at raw
  exact SP1Clean.HostBoundary.source_bound _ _ _ _ _ _ _ _ raw

omit [Fact (2 ^ 25 < p)] in
/-- The boundary uses queue, bank, and terminal state, with no record or CPU/word-cursor edge. -/
theorem boundary_silent (channel : RawChannel (ZMod p)) (different : channel ≠ stateChannel.toRaw) :
    channel ≠ (HostCommitChip.stateChannel false).toRaw →
    channel ≠ (HostCommitChip.stateChannel true).toRaw →
    channel ≠ HostExitBoundary.channel.toRaw →
    channel ∉ (boundary source final bankFinal).circuit.channels := by
  intro commit deferred terminal
  simp only [boundary, HostBoundary.closed, HostBoundary.circuit, circuit_norm,
    List.mem_cons, List.not_mem_nil, different, commit, deferred, terminal, or_self, not_false_eq_true]

omit [Fact (2 ^ 25 < p)] in
/-- Visibility follows from the names of the actual hidden channels. -/
theorem visible_of_name (channel : RawChannel (ZMod p))
    (visible : channel.name ∉ (hiddenChannels (p := p)).map RawChannel.name) :
    channel ∉ hiddenChannels (p := p) :=
  fun member => visible (List.mem_map_of_mem (f := RawChannel.name) member)

/-- The complete HostCall handoff is unchanged by the queue, bank and exit endpoints. -/
theorem projected_hostCall_balancedChannel
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) :
    (projected witness).BalancedChannel HostCallChip.channel.toRaw := by
  apply projected_balancedChannel witness balanced
  · exact List.mem_append_left _ (List.mem_cons_self ..)
  · exact boundary_silent _
      (by simp [HostCallChip.channel, stateChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, HostExitBoundary.channel, Channel.toRaw])
  · exact visible_of_name _ (of_decide_eq_true rfl)

/-- Per-call word cursors have no traffic in the queue, bank or terminal boundary. -/
theorem projected_cursor_balancedChannel
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) :
    (projected witness).BalancedChannel HintReadWordChip.stateChannel.toRaw := by
  apply projected_balancedChannel witness balanced
  · simp [HostHintReadLocal.ensemble, HostLocalHandoff.ensemble, HostLocalCore.ensemble,
      PublicVerifier.install, HostLocalCore.baseEnsemble, HostLocalCore.registry]
  · exact boundary_silent _
      (by simp [HintReadWordChip.stateChannel, stateChannel, Channel.toRaw])
      (by simp [HintReadWordChip.stateChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [HintReadWordChip.stateChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [HintReadWordChip.stateChannel, HostExitBoundary.channel, Channel.toRaw])
  · exact visible_of_name _ (of_decide_eq_true rfl)

/-- Write permissions are untouched by queue, bank and terminal endpoint traffic. -/
theorem projected_permission_balancedChannel
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) :
    (projected witness).BalancedChannel WritePermissionProvider.channel.toRaw := by
  apply projected_balancedChannel witness balanced
  · simp [HostHintReadLocal.ensemble, HostLocalHandoff.ensemble, HostLocalCore.ensemble,
      PublicVerifier.install, HostLocalCore.baseEnsemble, HostLocalCore.registry]
  · exact boundary_silent _
      (by simp [WritePermissionProvider.channel, stateChannel, Channel.toRaw])
      (by simp [WritePermissionProvider.channel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [WritePermissionProvider.channel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [WritePermissionProvider.channel, HostExitBoundary.channel, Channel.toRaw])
  · exact visible_of_name _ (of_decide_eq_true rfl)

/-- Queue, bank and terminal endpoints retain the fixed writable-interval ledger unchanged. -/
theorem projected_permission_membership_balancedChannel
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) :
    (projected witness).BalancedChannel image.writePermissionTable.channel.toRaw := by
  apply projected_balancedChannel witness balanced
  · simp [HostHintReadLocal.ensemble, HostLocalHandoff.ensemble, HostLocalCore.ensemble,
      PublicVerifier.install, HostLocalCore.baseEnsemble, HostLocalCore.registry]
  · apply boundary_silent
    all_goals simp [StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows,
      stateChannel, HostCommitChip.stateChannel, HostExitBoundary.channel, Channel.toRaw]
  · apply visible_of_name
    simp only [StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw_name]
    exact of_decide_eq_true rfl

private theorem boundary_core_silent (channel : RawChannel (ZMod p))
    (registered : channel ∈ (LocalCore.baseEnsemble image source).channels) :
    channel ∉ (boundary source final bankFinal).circuit.channels := by
  have checked : (LocalCore.baseEnsemble (p := p) image source).channels.all
      (fun core => !((boundary source final bankFinal).circuit.channels.map RawChannel.name).contains core.name) = true := by
    simp only [LocalCore.baseEnsemble, List.all_cons, StaticTable.channel, InitialMemoryLookup.membership,
      MemorySnapshot.registerTable, StaticTable.ofRows]
    rfl
  intro used
  have absent := List.all_eq_true.mp checked channel registered
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)] at absent
  exact Bool.noConfusion absent

/-- No core channel is a final-memory receipt channel. -/
theorem core_visible (channel : RawChannel (ZMod p))
    (registered : channel ∈ (LocalCore.baseEnsemble image source).channels) :
    channel ∉ hiddenChannels (p := p) := by
  have checked : (LocalCore.baseEnsemble (p := p) image source).channels.all
      (fun core => !((hiddenChannels (p := p)).map RawChannel.name).contains core.name) = true := by
    simp only [LocalCore.baseEnsemble, List.all_cons, StaticTable.channel, InitialMemoryLookup.membership,
      MemorySnapshot.registerTable, StaticTable.ofRows]
    rfl
  intro member
  have absent := List.all_eq_true.mp checked channel registered
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) member)] at absent
  exact Bool.noConfusion absent

/-- The installed host boundary retains every signed occurrence on each original core channel. -/
theorem projected_core_interactions
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (channel : RawChannel (ZMod p)) (registered : channel ∈ (LocalCore.baseEnsemble image source).channels) :
    (projected witness).interactionsWith channel = witness.interactionsWith channel :=
  projected_silent_interactions witness channel
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ registered)))))
    (boundary_core_silent channel registered)

/-- Core channels, including Memory and its private ordering ledgers, have no host-boundary traffic. -/
theorem projected_core_balancedChannel
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) (channel : RawChannel (ZMod p))
    (registered : channel ∈ (LocalCore.baseEnsemble image source).channels) :
    (projected witness).BalancedChannel channel := by
  apply projected_balancedChannel witness balanced channel
  · exact List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ registered))))
  · exact boundary_core_silent channel registered
  · exact core_visible channel registered

/-- Authentication uses only the byte, node and word ledgers, all untouched by the boundary. -/
theorem record_channels
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (balanced : Balanced witness) : RecordChannels (projected witness) := by
  refine ⟨projected_balancedChannel witness balanced _ ?_ ?_ ?_,
    projected_balancedChannel witness balanced _ ?_ ?_ ?_, projected_balancedChannel witness balanced _ ?_ ?_ ?_⟩
  · simp [HostHintReadLocal.ensemble, HostLocalHandoff.ensemble, HostLocalCore.ensemble, PublicVerifier.install,
      HostLocalCore.baseEnsemble, HostLocalCore.registry, LocalCore.baseEnsemble, sp1Ensemble_channels]
  · exact boundary_silent _ (by simp [Channels.byteChannel, stateChannel, Channel.toRaw])
      (by simp [Channels.byteChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [Channels.byteChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [Channels.byteChannel, HostExitBoundary.channel, Channel.toRaw])
  · exact visible_of_name _ (of_decide_eq_true rfl)
  · apply auxiliary_channel_registered image source others resources channels HostHintReadCoverage.handler
      (by simp [receiver])
    simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]
  · exact boundary_silent _ (by simp [nodeChannel, stateChannel, Channel.toRaw])
      (by simp [nodeChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [nodeChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [nodeChannel, HostExitBoundary.channel, Channel.toRaw])
  · exact visible_of_name _ (of_decide_eq_true rfl)
  · apply auxiliary_channel_registered image source others resources channels HostHintReadCoverage.handler
      (by simp [receiver])
    simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]
  · exact boundary_silent _ (by simp [wordChannel, stateChannel, Channel.toRaw])
      (by simp [wordChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [wordChannel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [wordChannel, HostExitBoundary.channel, Channel.toRaw])
  · exact visible_of_name _ (of_decide_eq_true rfl)

omit [Fact (2 ^ 25 < p)] in
private theorem boundary_checker_silent (base : Ensemble (ZMod p) SP1PublicIO) :
    (LocalSourceBoundary.checker image source).channel base ∉
      (boundary source final bankFinal).circuit.channels := by
  have absent : 1 ∉ (boundaryChannels (p := p)).map RawChannel.arity := of_decide_eq_true rfl
  exact fun used => absent (List.mem_map_of_mem (f := RawChannel.arity)
    (boundary_channels_subset source final bankFinal used))

/-- Source authentication and CPU chronology survive removal of the host-only endpoints. -/
theorem projected_orderingChannels
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (interface : ExtensionInterface others resources)
    (constraints : witness.Constraints) (balanced : Balanced witness) :
    LocalCore.OrderingChannels (HostLocalCore.localWitness (projected witness)) := by
  have byte := HostLocalCore.byte_guarantees (projected witness) (auxiliaryInterface interface)
    (projected_constraints witness constraints) (record_channels witness balanced).byte
  apply HostLocalCore.orderingChannels_of_guarantees (projected witness) (auxiliaryInterface interface) byte.1 byte.2
  · apply projected_balancedChannel witness balanced
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact boundary_checker_silent _
    · exact verifier_visible _ _
  · exact projected_core_balancedChannel witness balanced _
      (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])

/-- Separate actual verifier emissions from the physical projection, preserving every occurrence.
The singleton is only a local ledger representation evaluated at the original canonical data. -/
theorem interactions_split
    (witness : EnsembleWitness (ensemble image source final bankFinal others resources channels names channelNames tableChannels boundaryChannels))
    (channel : RawChannel (ZMod p))
    (registered : channel ∈ (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels).channels) :
    (witness.interactionsWith channel).Perm ((projected witness).interactionsWith channel ++
      (boundary source final bankFinal).interactionsWith witness.data channel) := by
  have different : (boundary source final bankFinal).channel
      (HostHintReadLocal.ensemble image source others resources channels names channelNames tableChannels) ≠ channel := by
    intro same
    exact (boundary source final bankFinal).channel_not_mem _ (same ▸ registered)
  have split := (boundary source final bankFinal).interactionView_interactions_perm (underlying witness) channel
  rw [(boundary source final bankFinal).interactionView_interactions _ _ different, underlying_data] at split
  exact (List.Perm.of_eq (HaltPadding.interactions witness channel).symm).trans split

variable {availableNames : ((HostLocalCore.tables image source
    ((receiver :: HostCallReceivers.available).map (·.component) ++ (wordResources ++ resources))).map
      (·.circuit.name)).Nodup}

variable {availableTableChannels : ∀ component ∈
    (receiver :: HostCallReceivers.available).map (·.component) ++ (wordResources ++ resources),
    component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}

theorem extraTables_eq
    (witness : EnsembleWitness (ensemble image source final bankFinal HostCallReceivers.available resources channels availableNames channelNames availableTableChannels boundaryChannels)) :
    extraTables (projected witness) = witness.tables.drop 86 := by
  change ((HostLocalCore.auxiliaryTables (projected witness)).drop 21).drop 2 = _
  simp only [projected_auxiliaryTables, List.drop_drop, ProtectedLocalCore.tables_length, Nat.reduceAdd]

/-- The original queue ledger has exactly the three handler families and the published
boundary pair. This permutation remains available when an outer ensemble adds new queue edges. -/
theorem queue_ledger
    (witness : EnsembleWitness (ensemble image source final bankFinal HostCallReceivers.available resources channels availableNames channelNames availableTableChannels boundaryChannels))
    (silent : ∀ component ∈ resources, stateChannel.toRaw ∉ component.circuit.channels) :
    (witness.interactionsWith stateChannel.toRaw).Perm
      ((queueTables (projected witness)).flatMap (·.interactionsWith stateChannel.toRaw) ++
        [stateChannel.pushedValue (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints),stateChannel.pulledValue final]) := by
  have registered := auxiliary_channel_registered image source HostCallReceivers.available resources channels
    (names := availableNames) (channelNames := channelNames) (tableChannels := availableTableChannels) HostHintReadCoverage.handler (by simp [receiver]) stateChannel.toRaw
    (by simp [HostHintReadCoverage.handler, HostHintReadChip.component, HostHintReadChip.guardedCircuit, Guarded.circuit, HostHintReadChip.circuit, circuit_norm])
  have ledger := interactions_split witness stateChannel.toRaw registered
  have extra : (extraTables (projected witness)).flatMap (·.interactionsWith stateChannel.toRaw) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro table member
    apply table.interactionsWith_nil_of_channel_not_mem
    apply silent table.component
    rw [← extraTables_components (projected witness)]
    exact List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rwa [queue_interactions,extra,List.append_nil,ClosedVerifier.interactionsWith,ClosedVerifier.operations,
    HostBoundary.closed_main,SP1Clean.HostBoundary.queue_values] at ledger

/-- The complete queue ledger includes the verifier's endpoints and each physical handler row. -/
theorem queue_balanced
    (witness : EnsembleWitness (ensemble image source final bankFinal HostCallReceivers.available resources channels availableNames channelNames availableTableChannels boundaryChannels))
    (silent : ∀ component ∈ resources, stateChannel.toRaw ∉ component.circuit.channels)
    (balanced : Balanced witness) :
    BalancedInteractions ([stateChannel.pushedValue (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints),
      stateChannel.pulledValue final] ++
      (queueTables (projected witness)).flatMap (·.interactionsWith stateChannel.toRaw)) := by
  have registered := auxiliary_channel_registered image source HostCallReceivers.available resources channels
    (names := availableNames) (channelNames := channelNames) (tableChannels := availableTableChannels) HostHintReadCoverage.handler (by simp [receiver]) stateChannel.toRaw
    (by simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm])
  exact BalancedInteractions.of_perm
    (balanced stateChannel.toRaw (List.mem_append_left _ registered) (visible_of_name _ (of_decide_eq_true rfl)))
    ((queue_ledger witness silent).trans (List.perm_append_comm ..))

/-- Every actual queue-handler row lies on the uniquely anchored path. Record authentication
is retained for dynamic providers; this version covers resources without additional queue edges. -/
theorem queue_ordered
    (witness : EnsembleWitness (ensemble image source final bankFinal HostCallReceivers.available resources channels availableNames channelNames availableTableChannels boundaryChannels))
    (interface : ExtensionInterface HostCallReceivers.available resources)
    (store : HintQueue.Store) (authenticated : RecordAuthentication (projected witness) store)
    (silent : ∀ component ∈ resources, stateChannel.toRaw ∉ component.circuit.channels)
    (constraints : witness.Constraints) (balanced : Balanced witness) :
    ∃ path : List (HostQueueOrder.Row (p := p)),
      path.Perm (HostQueueOrder.activeRows (queueTables (projected witness))) ∧
      Multiset.Walk.IsWalk HostQueueOrder.edge (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) final path := by
  have ordered := HostQueueOrder.ordered _ (queueTables_aligned (projected witness))
    (queue_specs (projected witness) interface store authenticated (projected_constraints witness constraints)
      (record_channels witness balanced)) _ final
    (by simpa only [projected_data] using queue_balanced witness silent balanced)
  simpa only [projected_data] using ordered

variable {extra : List (Component (ZMod p))} [GroundingResources extra]

/-- No source record table or target validator carries a queue edge. -/
theorem source_queue_silent :
    ∀ component ∈ sourceResources (p := p) source.host.io.hints ++ extra,
      stateChannel.toRaw ∉ component.circuit.channels := by
  intro component member used
  rcases List.mem_append.mp member with fixed | added
  · rcases List.mem_append.mp fixed with bank | observed
    · have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
      simp only [bankResources, List.mem_cons, List.not_mem_nil, or_false] at bank
      rcases bank with rfl | rfl | rfl | rfl <;> change false = true at present <;> exact Bool.noConfusion present
    · exact tables_silent component observed _
        (by simp [stateChannel, Channels.byteChannel, Channel.toRaw])
        (by simp [stateChannel, InstructionReceipt.channel, Channel.toRaw])
        (by simp [stateChannel, OrdinaryObservation.stateChannel, Channel.toRaw]) used
  · exact GroundingResources.silent (extra := extra) (channel := stateChannel.toRaw) (by simp [groundingChannels]) component added used

variable {sourceNames : HostFinalMemory.UniqueNames image source extra HostCallReceivers.available
    (sourceResources source.host.io.hints)}
  [sourceRegistration : HostFinalMemory.Registration image source extra HostCallReceivers.available
    (sourceResources source.host.io.hints) channels]

/-- The projected CPU inherits all ordering channels from the registered host witness. -/
theorem SourceWitness.orderingChannels
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) (balanced : HostHintQueueBoundary.Balanced witness) :
    LocalCore.OrderingChannels (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)) :=
  HostHintQueueBoundary.projected_orderingChannels witness (GroundingResources.sourceInterface source.host.io.hints extra) constraints balanced

omit [GroundingResources extra] in
/-- Projecting the host and CPU rows preserves the verifier-owned endpoints. -/
theorem SourceWitness.localPublicInput
    (witness : HostHintQueueBoundary.SourceWitness image source final bankFinal extra channels sourceNames) :
    (HostLocalCore.localWitness (HostHintQueueBoundary.projected witness)).publicInput = witness.publicInput := by
  rw [HostLocalCore.localWitness_publicInput, HostHintQueueBoundary.projected_publicInput]

/-- The actual fixed provider tables authenticate immutable records, without a verifier resource. -/
theorem source_authentication
    (witness : SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) :
    RecordAuthentication (projected witness) (HintQueue.ofList source.host.io.hints).1 :=
  source_record_authentication (projected witness)
    (fun _ added => ⟨GroundingResources.silent (extra := extra) (channel := nodeChannel.toRaw) (by simp [groundingChannels]) _ added,
      GroundingResources.silent (extra := extra) (channel := wordChannel.toRaw) (by simp [groundingChannels]) _ added⟩)
    _ (.refl _) (projected_constraints witness constraints)

/-- The source/HINT_LEN/HINT_READ registration needs no record-authentication or endpoint premise.
This is a token-path theorem; semantic replay is established in `HostHintQueueHistory`. -/
theorem source_queue_ordered
    (witness : SourceWitness image source final bankFinal extra channels sourceNames)
    (constraints : witness.Constraints) (balanced : Balanced witness) :
    ∃ path : List (HostQueueOrder.Row (p := p)),
      path.Perm (HostQueueOrder.activeRows (queueTables (projected witness))) ∧
      Multiset.Walk.IsWalk HostQueueOrder.edge (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) final path := by
  apply queue_ordered witness (GroundingResources.sourceInterface source.host.io.hints extra) (HintQueue.ofList source.host.io.hints).1
    _ _ constraints balanced
  · exact source_authentication witness constraints
  · exact source_queue_silent

end SP1Clean.Soundness.HostHintQueueBoundary
