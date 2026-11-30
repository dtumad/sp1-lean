import SP1Clean.Soundness.HostHintRecordSources
import SP1Clean.Soundness.HostHintReadLocal
import SP1Clean.Soundness.HostLocalCoreAuthentication
import SP1Clean.Native.Operations.HostCommitBoundary
import SP1Clean.Soundness.OrdinaryObservationResources

/-! # Record authentication in the installed HINT_READ assembly

The retained core is silent on immutable hint records. The handler, word consumers, and existing
non-RAM handlers cannot create records. Fixed source components establish their own contracts;
future allocation providers must prove the same source interface. Actual whole-witness balance
therefore establishes both local channel guarantees and immutable contents for every requested
record. The store here may include future allocations; `HostHintReadLocalExecution` restricts
bindings to the current frontier using current-head truth and the actual cursor path.
-/

namespace SP1Clean.Soundness.HostHintReadLocal

open Circuit Air.Flat Semantics Semantics.HintQueue HostHintReadHandoff HostHintQueue

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

local instance recordClockBound : Fact (2 ^ 24 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩
local instance recordLimbBound : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

variable {image : ProgramImage} {source : ExecutionSnapshot}
  {others : List (HostLocalHandoff.Receiver (p := p))} {resources : List (Component (ZMod p))}
  {channels : List (RawChannel (ZMod p))}
  {names : ((HostLocalCore.tables image source ((receiver :: others).map (·.component) ++ (wordResources ++ resources))).map (·.circuit.name)).Nodup}
    {channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup}
    {tableChannels : ∀ component ∈ ((receiver :: others).map (·.component) ++ (wordResources ++ resources)),
      component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}

theorem auxiliary_record_sources (store : Store)
    (sources : ∀ component ∈ others.map (·.component) ++ resources,
      HostHintRecordSources.Authenticates store component) :
    ∀ component ∈ (receiver :: others).map (·.component) ++ (wordResources ++ resources),
      HostHintRecordSources.Authenticates store component := by
  intro component member
  simp only [List.map_cons, List.mem_append, List.mem_cons, wordResources, receiver,
    List.not_mem_nil, or_false] at member
  rcases member with (rfl | other) | ((rfl | rfl) | extra)
  · exact HostHintRecordSources.handler_authenticates store
  · exact sources component (List.mem_append_left _ other)
  · exact HostHintRecordSources.word_consumer_authenticates store false
  · exact HostHintRecordSources.word_consumer_authenticates store true
  · exact sources component (List.mem_append_right _ extra)

private theorem node_fresh : nodeChannel.toRaw ∉ (LocalCore.baseEnsemble (p := p) image source).channels :=
  LocalCore.not_mem_baseEnsemble_channels (by
    simp [LocalCore.baseChannelNames, nodeChannel, Channel.toRaw])

private theorem word_fresh : wordChannel.toRaw ∉ (LocalCore.baseEnsemble (p := p) image source).channels :=
  LocalCore.not_mem_baseEnsemble_channels (by
    simp [LocalCore.baseChannelNames, wordChannel, Channel.toRaw])

private theorem wrapper_node_silent : nodeChannel.toRaw ∉
    (HostCallLedger.producer (p := p)).circuit.channels := by
  intro used
  have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
  change false = true at present
  contradiction

private theorem wrapper_word_silent : wordChannel.toRaw ∉
    (HostCallLedger.producer (p := p)).circuit.channels := by
  intro used
  have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
  change false = true at present
  contradiction

/-- Actual source rows authenticate immutable contents. Dynamic allocations may establish this
after grounding their inputs; fixed providers derive it directly from local constraints. -/
def RecordAuthentication (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (store : Store) : Prop :=
  ∀ table ∈ HostLocalCore.auxiliaryTables witness,
    table.Authenticates nodeChannel (fun record => record.Valid ∧ record.Binds store) ∧
    table.Authenticates wordChannel (fun record => record.Valid ∧ record.Binds store)

theorem record_authentication_of_components
    (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (store : Store) (sources : ∀ component ∈ others.map (·.component) ++ resources,
      HostHintRecordSources.Authenticates store component)
    (constraints : witness.Constraints) : RecordAuthentication witness store := by
  intro table member
  have component := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [HostLocalCore.auxiliaryTables_components] at component
  have source := auxiliary_record_sources store sources table.component component
  have checked := constraints table (List.mem_of_mem_drop member)
  exact ⟨Table.Authenticates.of_component table _ _ source.node checked,
    Table.Authenticates.of_component table _ _ source.word checked⟩

/-- The three closed ledgers needed to authenticate local record consumers.
Queue and commitment endpoints remain in the enclosing verifier's ledger. -/
structure RecordChannels (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels)) : Prop where
  byte : witness.BalancedChannel Channels.byteChannel.toRaw
  node : witness.BalancedChannel nodeChannel.toRaw
  word : witness.BalancedChannel wordChannel.toRaw

/-- Whole-ensemble balance supplies the local authentication channels when no boundary is removed. -/
theorem RecordChannels.of_balanced
    (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (balanced : witness.BalancedChannels) : RecordChannels witness := by
  refine ⟨balanced _ ?_, balanced _ ?_, balanced _ ?_⟩
  · simp [ensemble, HostLocalHandoff.ensemble, HostLocalCore.ensemble, PublicVerifier.install,
      HostLocalCore.baseEnsemble, HostLocalCore.registry, LocalCore.baseEnsemble, sp1Ensemble_channels]
  all_goals
    apply auxiliary_channel_registered image source others resources channels HostHintReadCoverage.handler
      (by simp [receiver])
    simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]

theorem node_authenticated (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (store : Store) (authenticated : RecordAuthentication witness store)
    (balanced : witness.BalancedChannel nodeChannel.toRaw) (record : NodeRecord (ZMod p))
    (member : nodeChannel.pulledValue record ∈ witness.interactionsWith nodeChannel.toRaw) :
    record.Valid ∧ record.Binds store := by
  apply HostLocalCore.authenticated_auxiliary_pull witness nodeChannel ?_ node_fresh
    (by simp [nodeChannel, WritePermissionProvider.channel, Channel.toRaw])
    (by simp [nodeChannel, StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw]) wrapper_node_silent
    (fun record => record.Valid ∧ record.Binds store)
    (fun table member => (authenticated table member).1) balanced record member
  · apply tableChannels HostHintReadCoverage.handler (by simp [receiver])
    simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]

theorem word_authenticated (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (store : Store) (authenticated : RecordAuthentication witness store)
    (balanced : witness.BalancedChannel wordChannel.toRaw) (record : WordRecord (ZMod p))
    (member : wordChannel.pulledValue record ∈ witness.interactionsWith wordChannel.toRaw) :
    record.Valid ∧ record.Binds store := by
  apply HostLocalCore.authenticated_auxiliary_pull witness wordChannel ?_ word_fresh
    (by simp [wordChannel, WritePermissionProvider.channel, Channel.toRaw])
    (by simp [wordChannel, StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw]) wrapper_word_silent
    (fun record => record.Valid ∧ record.Binds store)
    (fun table member => (authenticated table member).2) balanced record member
  · apply tableChannels HostHintReadCoverage.handler (by simp [receiver])
    simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]

theorem node_guarantees (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (store : Store) (authenticated : RecordAuthentication witness store)
    (balanced : witness.BalancedChannel nodeChannel.toRaw) :
    ∀ table ∈ witness.tables, table.ChannelGuarantees nodeChannel.toRaw :=
  (witness.channelGuarantees_of_authenticated_pulls nodeChannel
    (fun record member => (node_authenticated witness store authenticated balanced record member).1)).2

theorem word_guarantees (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (store : Store) (authenticated : RecordAuthentication witness store)
    (balanced : witness.BalancedChannel wordChannel.toRaw) :
    ∀ table ∈ witness.tables, table.ChannelGuarantees wordChannel.toRaw :=
  (witness.channelGuarantees_of_authenticated_pulls wordChannel
    (fun record member => (word_authenticated witness store authenticated balanced record member).1)).2

/-- The guarded HINT_READ specification needs only its local assertions and its three consumed channel guarantees. -/
theorem handler_spec_of_channels (env : Environment (ZMod p))
    (constraints : (HostHintReadCoverage.handler (p := p)).operations.ConstraintsHold env)
    (bytes : HostHintReadCoverage.handler.operations.ChannelGuarantees Channels.byteChannel.toRaw env)
    (nodes : HostHintReadCoverage.handler.operations.ChannelGuarantees nodeChannel.toRaw env)
    (words : HostHintReadCoverage.handler.operations.ChannelGuarantees wordChannel.toRaw env) :
    HostHintReadCoverage.handler.Spec env := by
  apply (Component.weakSoundness (by intro _; trivial) constraints ?_).1
  rw [Operations.guarantees_iff _ _ _ (HostHintReadCoverage.handler.inChannelsOrGuarantees env)]
  intro channel member
  change channel ∈ [Channels.byteChannel.toRaw, Channels.byteChannel.toRaw, wordChannel.toRaw,
    Channels.byteChannel.toRaw, Channels.byteChannel.toRaw, nodeChannel.toRaw,
    HostCallChip.channel.toRaw, stateChannel.toRaw, HintReadWordChip.stateChannel.toRaw] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact bytes
    | exact nodes
    | exact words
    | exact Operations.channelGuarantees_of_trivial _
        (by simp [HostCallChip.channel, stateChannel, HintReadWordChip.stateChannel, Channel.toRaw]) _ _

theorem byte_guarantees (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (interface : ExtensionInterface others resources) (constraints : witness.Constraints)
    (balanced : witness.BalancedChannel Channels.byteChannel.toRaw) :
    ∀ table ∈ witness.tables, table.ChannelGuarantees Channels.byteChannel.toRaw :=
  (HostLocalCore.byte_guarantees witness (auxiliaryInterface interface) constraints balanced).2

/-- Handler row specifications follow from the installed AIR and its authenticated sources. -/
theorem handler_spec (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (interface : ExtensionInterface others resources) (store : Store)
    (authenticated : RecordAuthentication witness store)
    (constraints : witness.Constraints) (balanced : RecordChannels witness) :
    (handlerTable witness).Spec := by
  have member := handlerTable_mem witness
  have bytes := byte_guarantees witness interface constraints balanced.byte _ member
  have nodes := node_guarantees witness store authenticated balanced.node _ member
  have words := word_guarantees witness store authenticated balanced.word _ member
  intro physical present
  have checked := constraints _ member physical present
  have byte := bytes physical present
  have node := nodes physical present
  have word := words physical present
  rw [handlerTable_component] at checked byte node word ⊢
  exact handler_spec_of_channels _ checked byte node word

private theorem word_step_of_channels (last : Bool) (input : Var HintReadWordChip.Inputs (ZMod p))
    (offset : ℕ) (env : Environment (ZMod p))
    (constraints : ((HintReadWordChip.main last input).operations offset).ConstraintsHold env)
    (bytes : ((HintReadWordChip.main last input).operations offset).ChannelGuarantees Channels.byteChannel.toRaw env)
    (words : ((HintReadWordChip.main last input).operations offset).ChannelGuarantees wordChannel.toRaw env) :
    HintReadStep.Spec last ((eval env input).step last) := by
  let stepOffset := offset + HostRamAccessChip.circuit.localLength input.ram
  have retained : ⟨stepOffset, (HintReadStep.circuit last).toSubcircuit stepOffset (input.step last)⟩ ∈
      ((HintReadWordChip.main last input).operations offset).subcircuits := by
    simp only [HintReadWordChip.main, circuit_norm, Operations.subcircuits, stepOffset]
    simp
  have checked := constraintsHold_generalSubcircuit_of_mem env _ (HintReadStep.circuit last)
    (input.step last) stepOffset retained constraints
  have guarantees : (((HintReadStep.circuit last).main (input.step last)).operations stepOffset).FullGuarantees env := by
    rw [(HintReadStep.circuit last).guarantees_iff]
    intro channel member
    have parent : ((HintReadWordChip.main last input).operations offset).ChannelGuarantees channel env := by
      change channel ∈ [wordChannel.toRaw, Channels.byteChannel.toRaw, Channels.byteChannel.toRaw] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact words
      · exact bytes
      · exact bytes
    exact (channelGuarantees_toSubcircuit_generalFormalCircuit channel env (HintReadStep.circuit last)
      stepOffset (input.step last)).mp
      (channelGuarantees_subcircuit_of_mem channel env _ _ retained parent)
  have valid := ((HintReadStep.circuit last).original_full_soundness stepOffset env
    (input.step last) (by trivial) checked guarantees).1
  have evaluated : eval env (input.step last) = (eval env input).step last := by
    rcases input with ⟨ram, pointer, index, nextIndex, nextAddress⟩
    rcases ram with ⟨access, high, low0, low1, addr0, addr1, addr2, value⟩
    cases last <;> simp only [HintReadWordChip.Inputs.step, HintReadWordChip.Inputs.address, circuit_norm]
  change HintReadStep.Spec last (eval env (input.step last)) at valid
  rwa [evaluated] at valid

/-- Word steps need only the physical constraints, byte ranges, and authenticated hint
word records. All three facts can be projected from a larger host assembly. -/
theorem word_steps_of_guarantees (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (constraints : witness.Constraints)
    (bytes : ∀ table ∈ wordTables witness, table.ChannelGuarantees Channels.byteChannel.toRaw)
    (words : ∀ table ∈ wordTables witness, table.ChannelGuarantees wordChannel.toRaw) :
    HintReadCoverage.Steps (TransitionView.readIndexedRows HintReadCoverage.variants (wordTables witness)) := by
  constructor
  · exact HintReadCoverage.rows_activity_binary _ (wordTables_aligned witness)
      (fun table member => constraints table (wordTables_mem witness table member))
  · intro row member
    rw [HintReadCoverage.activeRows_readIndexedRows] at member
    obtain ⟨member, active⟩ := HintReadCoverage.mem_active_rows.mp member
    obtain ⟨⟨last, table⟩, paired, mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨physical, physicalMem, rfl⟩ := List.mem_map.mp mapped
    have component := List.forall₂_zip (wordTables_aligned witness) paired
    have present := (List.of_mem_zip paired).2
    have checked := constraints table (wordTables_mem witness table present) physical physicalMem
    have bytes := bytes table present physical physicalMem
    have words := words table present physical physicalMem
    rw [← component] at checked bytes words
    have valid := word_step_of_channels last (varFromOffset (F := ZMod p) HintReadWordChip.RowInput 0).1
      (size HintReadWordChip.RowInput) (table.environment physical)
      (HintReadCoverage.active_constraints (last, table.environment physical) active checked)
      (HintReadCoverage.active_channelGuarantees (last, table.environment physical) _ active bytes)
      (HintReadCoverage.active_channelGuarantees (last, table.environment physical) _ active words)
    rwa [HintReadCoverage.eval_rowInput (last, table.environment physical)] at valid

/-- Every installed consumer's authenticated word and exact successor follow from Byte/record
balance and the bundled step circuit. No prior RAM representation guarantee is required. -/
theorem word_steps (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (interface : ExtensionInterface others resources) (store : Store)
    (authenticated : RecordAuthentication witness store)
    (constraints : witness.Constraints) (balanced : RecordChannels witness) :
    HintReadCoverage.Steps (TransitionView.readIndexedRows HintReadCoverage.variants (wordTables witness)) :=
  word_steps_of_guarantees witness constraints
    (fun table inside => byte_guarantees witness interface constraints balanced.byte table (wordTables_mem witness table inside))
    (fun table inside => word_guarantees witness store authenticated balanced.word table (wordTables_mem witness table inside))

private theorem word_spec_of_channels (last : Bool) (env : Environment (ZMod p))
    (constraints : (HintReadCoverage.view last).component.operations.ConstraintsHold env)
    (bytes : (HintReadCoverage.view last).component.operations.ChannelGuarantees Channels.byteChannel.toRaw env)
    (memory : (HintReadCoverage.view last).component.operations.ChannelGuarantees Channels.memoryChannel.toRaw env)
    (words : (HintReadCoverage.view last).component.operations.ChannelGuarantees wordChannel.toRaw env) :
    (HintReadCoverage.view last).component.Spec env := by
  apply (Component.weakSoundness (by intro _; trivial) constraints ?_).1
  rw [Operations.guarantees_iff _ _ _ ((HintReadCoverage.view last).component.inChannelsOrGuarantees env)]
  intro channel member
  cases last
  all_goals
    change channel ∈ [Channels.byteChannel.toRaw, Channels.memoryChannel.toRaw, wordChannel.toRaw,
      Channels.byteChannel.toRaw, Channels.byteChannel.toRaw, HostRamAccessChip.channel.toRaw,
      WritePermissionProvider.channel.toRaw, WritePermissionProvider.channel.toRaw,
      WritePermissionProvider.channel.toRaw, WritePermissionProvider.channel.toRaw,
      WritePermissionProvider.channel.toRaw, WritePermissionProvider.channel.toRaw,
      WritePermissionProvider.channel.toRaw, WritePermissionProvider.channel.toRaw,
      HintReadWordChip.stateChannel.toRaw] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact bytes
    | exact memory
    | exact words
    | exact Operations.channelGuarantees_of_trivial _
        (by simp [HostRamAccessChip.channel, WritePermissionProvider.channel,
          HintReadWordChip.stateChannel, Channel.toRaw]) _ _

/-- The word rows' remaining representation dependency is exactly their actual Memory guarantees.
Immutable words and Byte guarantees are derived from the installed sources and balance. -/
theorem word_spec (witness : EnsembleWitness (ensemble image source others resources channels names channelNames tableChannels))
    (interface : ExtensionInterface others resources) (store : Store)
    (authenticated : RecordAuthentication witness store)
    (constraints : witness.Constraints) (balanced : RecordChannels witness)
    (memory : ∀ table ∈ wordTables witness, table.ChannelGuarantees Channels.memoryChannel.toRaw) :
    ∀ table ∈ wordTables witness, table.Spec := by
  intro table member
  have present := wordTables_mem witness table member
  have byte := byte_guarantees witness interface constraints balanced.byte table present
  have word := word_guarantees witness store authenticated balanced.word table present
  have component := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [wordTables_components] at component
  simp only [wordResources, List.mem_cons, List.not_mem_nil, or_false] at component
  have checked := constraints table present
  have mem := memory table member
  rcases component with component | component
  all_goals
    intro physical physicalMem
    have checkedRow := checked physical physicalMem
    have byteRow := byte physical physicalMem
    have wordRow := word physical physicalMem
    have memoryRow := mem physical physicalMem
    rw [component] at checkedRow byteRow wordRow memoryRow ⊢
    exact word_spec_of_channels _ _ checkedRow byteRow memoryRow wordRow

/-- Source hint records and the two physical bank terminals. -/
def bankResources (hints : List Bytes) : List (Component (ZMod p)) :=
  [HostHintQueue.source hints, HostHintQueue.sourceWord hints,
    { circuit := HostCommitBoundary.terminal false, Assumptions := (HostCommitBoundary.terminal false).Assumptions, generation := HostCommitBoundary.terminalGeneration false }, { circuit := HostCommitBoundary.terminal true, Assumptions := (HostCommitBoundary.terminal true).Assumptions, generation := HostCommitBoundary.terminalGeneration true }]

/-- The bank resources and the four ordinary observation tables. The verifier supplies their
endpoints. -/
def sourceResources (hints : List Bytes) : List (Component (ZMod p)) :=
  bankResources hints ++ Soundness.OrdinaryObservation.tables

/-- Every observation table uses only the Byte channel, the receipt protocol and its links. -/
theorem tables_channels (component : Component (ZMod p))
    (member : component ∈ Soundness.OrdinaryObservation.tables (p := p)) :
    component.circuit.channels ⊆ [Channels.byteChannel.toRaw, InstructionReceipt.channel.toRaw,
      OrdinaryObservation.stateChannel.toRaw] := by
  simp only [Soundness.OrdinaryObservation.tables, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact Soundness.OrdinaryObservation.consumer_channels
  all_goals
    rw [Soundness.OrdinaryObservation.terminal_channels]
    simp

/-- An observation table is silent on every other channel. -/
theorem tables_silent (component : Component (ZMod p))
    (member : component ∈ Soundness.OrdinaryObservation.tables (p := p)) (channel : RawChannel (ZMod p))
    (byte : channel ≠ Channels.byteChannel.toRaw) (receipt : channel ≠ InstructionReceipt.channel.toRaw)
    (observation : channel ≠ OrdinaryObservation.stateChannel.toRaw) :
    channel ∉ component.circuit.channels := fun used => by
  have listed := tables_channels component member used
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> contradiction

/-- The observation tables request Byte checks without owing them, and touch no State link. -/
theorem tables_interface : HostLocalCore.AuxiliaryInterface (Soundness.OrdinaryObservation.tables (p := p)) := by
  apply HostLocalCore.AuxiliaryInterface.of_channels
  · intro component member
    simp only [Soundness.OrdinaryObservation.tables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      simp [Soundness.OrdinaryObservation.consumer, Soundness.OrdinaryObservation.terminalComponent,
        OrdinaryObservation.guardedCircuit, Guarded.circuit_channelsWithRequirements,
        OrdinaryObservation.circuit, OrdinaryObservation.terminal, OrdinaryObservation.terminalEmpty,
        OrdinaryObservation.terminalNonempty, OrdinaryObservation.terminalAny, Channels.byteChannel,
        InstructionReceipt.channel, OrdinaryObservation.stateChannel, Channel.toRaw]
  · intro component member
    exact tables_silent component member _
      (by simp [Channels.stateChannel, Channels.byteChannel, Channel.toRaw])
      (by simp [Channels.stateChannel, InstructionReceipt.channel, Channel.toRaw])
      (by simp [Channels.stateChannel, OrdinaryObservation.stateChannel, Channel.toRaw])

private theorem source_auxiliary_names (includeVerify : Bool) (hints : List Bytes) :
    (((receiver (p := p) :: HostCallReceivers.availableFor includeVerify).map
      (fun view : HostLocalHandoff.Receiver (p := p) => view.component) ++
      (wordResources ++ sourceResources hints)).map (fun component : Component (ZMod p) => component.circuit.name)) =
    ["sp1.native.hint_read", "sp1.native.host_halt", if includeVerify then "sp1.native.enter_or_verify" else "sp1.native.enter",
      "sp1.native.commit.0", "sp1.native.commit.1", "sp1.native.commit.2",
      "sp1.native.commit.3", "sp1.native.commit.4", "sp1.native.commit.5",
      "sp1.native.commit.6", "sp1.native.commit.7", "sp1.native.commit_deferred.0",
      "sp1.native.commit_deferred.1", "sp1.native.commit_deferred.2", "sp1.native.commit_deferred.3",
      "sp1.native.commit_deferred.4", "sp1.native.commit_deferred.5", "sp1.native.commit_deferred.6",
      "sp1.native.commit_deferred.7", "sp1.native.hint_len.nonempty", "sp1.native.hint_len.empty",
      "sp1.native.hint_read_word.next", "sp1.native.hint_read_word.last", "sp1.native.hint_node.source",
      "sp1.native.hint_word.source", "sp1.native.commit.terminal", "sp1.native.commit_deferred.terminal",
      "sp1.native.ordinary_observation", "sp1.native.ordinary_observation.terminal.empty",
      "sp1.native.ordinary_observation.terminal.nonempty", "sp1.native.ordinary_observation.terminal.any"] := by
  cases includeVerify <;> rfl

private theorem source_auxiliary_fresh (image : ProgramImage) (source : ExecutionSnapshot)
    (hints : List Bytes) (includeVerify : Bool) :
    (((ProtectedLocalCore.tables (p := p) image source).map
      (fun component : Component (ZMod p) => component.circuit.name)).set 58
      (HostCallLedger.producer (p := p)).circuit.name).all
      (fun name => !(((receiver (p := p) :: HostCallReceivers.availableFor includeVerify).map
        (fun view : HostLocalHandoff.Receiver (p := p) => view.component) ++
        (wordResources ++ sourceResources hints)).map
          (fun component : Component (ZMod p) => component.circuit.name)).contains name) = true := by
  rw [source_auxiliary_names]
  rw [ProtectedLocalCore.tables_names]
  simp only [LocalCore.tables, LocalCore.afterSourceTables, List.map_append, List.map_cons, List.map_nil,
    SnapshotMemoryEnsemble.registerMembership, StaticTable.component, StaticTable.provider,
    MemorySnapshot.registerTable, StaticTable.ofRows]
  cases includeVerify <;> rfl

/-- The concrete source inventory has distinct physical data keys, including each commit slot. -/
theorem source_unique_names (image : ProgramImage) (source : ExecutionSnapshot) (hints : List Bytes) (includeVerify : Bool := true) :
    ((HostLocalCore.tables (p := p) image source
      ((receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++ (wordResources ++ sourceResources hints))).map
        (·.circuit.name)).Nodup := by
  rw [HostLocalCore.tables_names, source_auxiliary_names, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply (ProtectedLocalCore.tables_unique_names image source).set
    rw [ProtectedLocalCore.tables_names]
    simp only [LocalCore.tables, LocalCore.afterSourceTables, List.map_append, List.map_cons, List.map_nil,
      SnapshotMemoryEnsemble.registerMembership, StaticTable.component, StaticTable.provider,
      MemorySnapshot.registerTable, StaticTable.ofRows]
    exact of_decide_eq_true rfl
  · cases includeVerify <;> exact of_decide_eq_true rfl
  · have fresh := source_auxiliary_fresh (p := p) image source hints includeVerify
    rw [source_auxiliary_names] at fresh
    intro a old b added same
    have absent := List.all_eq_true.mp fresh a old
    rw [List.contains_iff_mem.mpr (same.symm ▸ added)] at absent
    exact Bool.noConfusion absent

/-- Fixed source records authenticate from actual physical prefixes and canonical prover data.
An appended resource block silent on both record channels authenticates vacuously. No additional
source-validity or membership-balance premise is supplied by the caller. -/
theorem source_record_authentication {includeVerify : Bool} {extra : List (Component (ZMod p))}
    {names : ((HostLocalCore.tables image source ((receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++
      (wordResources ++ (sourceResources source.host.io.hints ++ extra)))).map (·.circuit.name)).Nodup}
    {channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup}
    {tableChannels : ∀ component ∈ ((receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++
      (wordResources ++ (sourceResources source.host.io.hints ++ extra))),
      component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify)
      (sourceResources source.host.io.hints ++ extra) channels names channelNames tableChannels))
    (silent : ∀ component ∈ extra,
      nodeChannel.toRaw ∉ component.circuit.channels ∧ wordChannel.toRaw ∉ component.circuit.channels)
    (store : Store) (extension : Extends (ofList source.host.io.hints).1 store)
    (constraints : witness.Constraints) : RecordAuthentication witness store := by
  intro table member
  have present := List.mem_of_mem_drop member
  have checked := constraints table present
  have fromComponent (authenticated : HostHintRecordSources.Authenticates store table.component) :
      table.Authenticates nodeChannel (fun record => record.Valid ∧ record.Binds store) ∧
      table.Authenticates wordChannel (fun record => record.Valid ∧ record.Binds store) :=
    ⟨Table.Authenticates.of_component table _ _ authenticated.node checked,
      Table.Authenticates.of_component table _ _ authenticated.word checked⟩
  have component := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [HostLocalCore.auxiliaryTables_components] at component
  simp only [List.map_cons, List.mem_append, List.mem_cons, wordResources, sourceResources,
    bankResources, List.not_mem_nil, or_false] at component
  rcases component with (handler | other) | ((next | last) | (((node | word | terminal | deferred) | observed) | added))
  · apply fromComponent
    rw [handler]
    exact HostHintRecordSources.handler_authenticates store
  · exact fromComponent (HostHintRecordSources.available_authenticates store table.component other)
  · apply fromComponent
    rw [next]
    exact HostHintRecordSources.word_consumer_authenticates store false
  · apply fromComponent
    rw [last]
    exact HostHintRecordSources.word_consumer_authenticates store true
  · have authenticated := HostHintRecordSources.source_node_authenticates source.host.io.hints table
      node checked
    exact ⟨authenticated.1.mono (fun _ valid => ⟨valid.1, valid.2.extend extension⟩),
      authenticated.2.mono (fun _ valid => ⟨valid.1, valid.2.extend extension⟩)⟩
  · have authenticated := HostHintRecordSources.source_word_authenticates source.host.io.hints table
      word checked
    exact ⟨authenticated.1.mono (fun _ valid => ⟨valid.1, valid.2.extend extension⟩),
      authenticated.2.mono (fun _ valid => ⟨valid.1, valid.2.extend extension⟩)⟩
  · apply fromComponent
    rw [terminal]
    constructor <;> apply Component.Authenticates.of_silent <;>
      simp [HostCommitBoundary.terminal, HostCommitChip.stateChannel, nodeChannel, wordChannel,
        Channel.toRaw, circuit_norm]
  · apply fromComponent
    rw [deferred]
    constructor <;> apply Component.Authenticates.of_silent <;>
      simp [HostCommitBoundary.terminal, HostCommitChip.stateChannel, nodeChannel, wordChannel,
        Channel.toRaw, circuit_norm]
  · exact fromComponent ⟨Component.Authenticates.of_silent _ _ _ (tables_silent _ observed _
        (by simp [nodeChannel, Channels.byteChannel, Channel.toRaw])
        (by simp [nodeChannel, InstructionReceipt.channel, Channel.toRaw])
        (by simp [nodeChannel, OrdinaryObservation.stateChannel, Channel.toRaw])),
      Component.Authenticates.of_silent _ _ _ (tables_silent _ observed _
        (by simp [wordChannel, Channels.byteChannel, Channel.toRaw])
        (by simp [wordChannel, InstructionReceipt.channel, Channel.toRaw])
        (by simp [wordChannel, OrdinaryObservation.stateChannel, Channel.toRaw]))⟩
  · exact fromComponent ⟨Component.Authenticates.of_silent _ _ _ (silent _ added).1,
      Component.Authenticates.of_silent _ _ _ (silent _ added).2⟩

theorem bank_interface (hints : List Bytes) (includeVerify : Bool := true) :
    ExtensionInterface (HostCallReceivers.availableFor (p := p) includeVerify) (bankResources hints) := by
  have sourceSilent (component : Component (ZMod p)) (member : component ∈ bankResources hints)
      (channel : RawChannel (ZMod p)) (node : channel ≠ nodeChannel.toRaw) (word : channel ≠ wordChannel.toRaw)
      (commit : channel ≠ (HostCommitChip.stateChannel false).toRaw)
      (deferred : channel ≠ (HostCommitChip.stateChannel true).toRaw) :
      channel ∉ component.circuit.channels := by
    simp only [bankResources, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · change channel ∉ [nodeChannel.toRaw]
      simpa only [List.mem_singleton] using node
    · change channel ∉ [wordChannel.toRaw]
      simpa only [List.mem_singleton] using word
    · simpa only [HostCommitBoundary.terminal, circuit_norm, List.mem_cons, List.not_mem_nil, or_false, or_self] using commit
    · simpa only [HostCommitBoundary.terminal, circuit_norm, List.mem_cons, List.not_mem_nil, or_false, or_self] using deferred
  constructor
  · constructor
    · intro component member env checked
      rcases List.mem_append.mp member with handler | fixed
      · exact (HostCallReceivers.auxiliaryInterface includeVerify).byte component handler env checked
      · apply Operations.requirements_of_not_mem _ _ _
          (component.inChannelsOrRequirements_of_constraints env checked)
        intro used
        exact sourceSilent component fixed Channels.byteChannel.toRaw
          (by simp [Channels.byteChannel, nodeChannel, Channel.toRaw])
          (by simp [Channels.byteChannel, wordChannel, Channel.toRaw])
          (by simp [Channels.byteChannel, HostCommitChip.stateChannel, Channel.toRaw])
          (by simp [Channels.byteChannel, HostCommitChip.stateChannel, Channel.toRaw])
          (List.mem_append_right _ used)
    · intro component member
      rcases List.mem_append.mp member with handler | fixed
      · exact (HostCallReceivers.auxiliaryInterface includeVerify).state component handler
      · exact sourceSilent component fixed Channels.stateChannel.toRaw
          (by simp [Channels.stateChannel, nodeChannel, Channel.toRaw])
          (by simp [Channels.stateChannel, wordChannel, Channel.toRaw])
          (by simp [Channels.stateChannel, HostCommitChip.stateChannel, Channel.toRaw])
          (by simp [Channels.stateChannel, HostCommitChip.stateChannel, Channel.toRaw])
  · intro component member
    exact sourceSilent component member HostCallChip.channel.toRaw
      (by simp [HostCallChip.channel, nodeChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, wordChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, HostCommitChip.stateChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, HostCommitChip.stateChannel, Channel.toRaw])
  · intro component member
    rcases List.mem_append.mp member with handler | fixed
    · exact (availableInterface includeVerify).cursor component (List.mem_append_left [] handler)
    · exact sourceSilent component fixed HintReadWordChip.stateChannel.toRaw
        (by simp [HintReadWordChip.stateChannel, nodeChannel, Channel.toRaw])
        (by simp [HintReadWordChip.stateChannel, wordChannel, Channel.toRaw])
        (by simp [HintReadWordChip.stateChannel, HostCommitChip.stateChannel, Channel.toRaw])
        (by simp [HintReadWordChip.stateChannel, HostCommitChip.stateChannel, Channel.toRaw])

/-- The observation tables join the bank resources without changing the host interface. -/
theorem source_interface (hints : List Bytes) (includeVerify : Bool := true) :
    ExtensionInterface (HostCallReceivers.availableFor (p := p) includeVerify) (sourceResources hints) :=
  (bank_interface hints includeVerify).appendResources tables_interface
    (fun component member => tables_silent component member _
      (by simp [HostCallChip.channel, Channels.byteChannel, Channel.toRaw])
      (by simp [HostCallChip.channel, InstructionReceipt.channel, Channel.toRaw])
      (by simp [HostCallChip.channel, OrdinaryObservation.stateChannel, Channel.toRaw]))
    (fun component member => tables_silent component member _
      (by simp [HintReadWordChip.stateChannel, Channels.byteChannel, Channel.toRaw])
      (by simp [HintReadWordChip.stateChannel, InstructionReceipt.channel, Channel.toRaw])
      (by simp [HintReadWordChip.stateChannel, OrdinaryObservation.stateChannel, Channel.toRaw]))

end SP1Clean.Soundness.HostHintReadLocal
