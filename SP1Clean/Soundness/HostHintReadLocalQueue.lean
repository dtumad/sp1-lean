import SP1Clean.Soundness.HostHintReadLocalRecords
import SP1Clean.Soundness.HostQueueOrder

/-! # The complete installed queue-state ledger

HINT_READ and both HINT_LEN variants occupy fixed physical handler positions. The retained
core, other implemented handlers, and RAM word consumers are silent on queue state. Every
remaining contribution comes from the actual extra resource tables; these must eventually
implement authenticated endpoints and allocations. In particular the fixed node/word source
registration alone has no queue endpoints and admits no active queue-handler rows.
-/

namespace SP1Clean.Soundness.HostHintReadLocal

open Circuit Air.Flat Semantics HostHintQueue HostHintReadHandoff

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

local instance queueClockBound : Fact (2 ^ 24 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩
local instance queueLimbBound : Fact (2 ^ 17 < p) := ⟨by have := Fact.out (p := 2 ^ 25 < p); omega⟩

variable {includeVerify : Bool}
variable {image : ProgramImage} {source : ExecutionSnapshot}
  {resources : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}
  {names : ((HostLocalCore.tables image source
    ((receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++
      (wordResources ++ resources))).map (·.circuit.name)).Nodup}
    {channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup}
    {tableChannels : ∀ component ∈ ((receiver :: HostCallReceivers.availableFor includeVerify).map (·.component) ++
      (wordResources ++ resources)),
      component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}

/-- HINT_READ followed by the two HINT_LEN variants, in the actual receiver registry. -/
def queueTables (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :=
  handlerTable witness :: (HostLocalHandoff.receiverTables witness).drop 19

/-- The first registered queue table contributes exactly its enabled handler environments. -/
theorem handler_mem_queue
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify)
      resources channels names channelNames tableChannels))
    (env : Environment (ZMod p)) :
    (none, env) ∈ HostQueueOrder.activeRows (queueTables witness) ↔
      env ∈ HostHintReadCoverage.activeEnvs (handlerTable witness) witness.data := by
  have shared : (handlerTable witness).data = witness.data := witness.same_data _ (handlerTable_mem witness)
  rw [queueTables, HostQueueOrder.read_mem_activeRows, shared]

def extraTables (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :=
  (HostLocalHandoff.resourceTables witness).drop 2

theorem queueTables_components
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    (queueTables witness).map (·.component) = HostQueueOrder.indices.map (fun index => (HostQueueOrder.view index).component) := by
  simp only [queueTables, List.map_cons, handlerTable_component, List.map_drop,
    HostLocalHandoff.receiverTables_components]
  rfl

theorem queueTables_aligned
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    List.Forall₂ (fun index table => (HostQueueOrder.view index).component = table.component)
      HostQueueOrder.indices (queueTables witness) := by
  have same : List.Forall₂ (· = ·)
      (HostQueueOrder.indices.map fun index => (HostQueueOrder.view (p := p) index).component)
      ((queueTables witness).map (·.component)) := by
    rw [List.forall₂_eq_eq_eq, queueTables_components]
  simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff] using same

theorem queueTables_mem
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (table : Table (ZMod p)) (member : table ∈ queueTables witness) : table ∈ witness.tables := by
  rcases List.mem_cons.mp member with rfl | member
  · exact handlerTable_mem witness
  · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop member))

theorem extraTables_components
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    (extraTables witness).map (·.component) = resources := by
  simp only [extraTables, List.map_drop]
  rw [HostLocalHandoff.resourceTables_components witness]
  simp only [wordResources, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]

private theorem queue_fresh : stateChannel.toRaw ∉ (LocalCore.baseEnsemble (p := p) image source).channels :=
  LocalCore.not_mem_baseEnsemble_channels (by
    simp [LocalCore.baseChannelNames, stateChannel, Channel.toRaw])

private theorem wrapper_queue_silent : stateChannel.toRaw ∉ (HostCallLedger.producer (p := p)).circuit.channels := by
  intro used
  have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
  change false = true at present
  contradiction

omit [Fact (2 ^ 25 < p)] in
/-- Keep physical lists opaque while checking a silent component block: unfolding the installed
inventory here duplicates its boundary views through the projected list operations. -/
private theorem tables_queue_silent (physical : List (Table (ZMod p)))
    (components : List (Component (ZMod p))) (same : physical.map (·.component) = components)
    (checked : components.all
      (fun component => !(component.circuit.channels.map RawChannel.name).contains (stateChannel (p := p)).toRaw.name) = true) :
    physical.flatMap (·.interactionsWith stateChannel.toRaw) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro table member
  apply table.interactionsWith_nil_of_channel_not_mem
  have mapped := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [same] at mapped
  intro used
  have silent := List.all_eq_true.mp checked table.component mapped
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)] at silent
  contradiction

private theorem control_queue_silent
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    (((HostLocalHandoff.receiverTables witness).drop 1).take 18).flatMap (·.interactionsWith stateChannel.toRaw) = [] := by
  apply tables_queue_silent _ (((HostCallReceivers.availableFor (p := p) includeVerify).map (·.component)).take 18)
  · simp only [List.map_take, List.map_drop, HostLocalHandoff.receiverTables_components,
      List.map_cons, List.drop_succ_cons, List.drop_zero]
  · cases includeVerify <;> rfl

private theorem word_queue_silent
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    (wordTables witness).flatMap (·.interactionsWith stateChannel.toRaw) = [] := by
  exact tables_queue_silent _ wordResources (wordTables_components witness) rfl

/-- This accounts for every installed table. No endpoint or future allocation contribution is dropped. -/
theorem queue_interactions
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels)) :
    witness.interactionsWith stateChannel.toRaw =
      (queueTables witness).flatMap (·.interactionsWith stateChannel.toRaw) ++
        (extraTables witness).flatMap (·.interactionsWith stateChannel.toRaw) := by
  rw [HostLocalCore.interactions_split_new witness _ (by
    apply tableChannels HostHintReadCoverage.handler (by simp [receiver])
    simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]) queue_fresh
    (by simp [stateChannel, WritePermissionProvider.channel, Channel.toRaw])
    (by simp [stateChannel, StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw])]
  have wrapper : (HostLocalCore.hostCallTable witness).interactionsWith stateChannel.toRaw = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    rw [HostLocalCore.hostCallTable_component]
    exact wrapper_queue_silent
  rw [wrapper, List.nil_append]
  have split : HostLocalHandoff.receiverTables witness ++ HostLocalHandoff.resourceTables witness =
      HostLocalCore.auxiliaryTables witness := List.take_append_drop _ _
  rw [← split, List.flatMap_append]
  have receivers : HostLocalHandoff.receiverTables witness =
      handlerTable witness :: (HostLocalHandoff.receiverTables witness).drop 1 := by
    have bound := (HostLocalHandoff.receiverTables_aligned witness).length_eq
    change (receiver :: HostCallReceivers.availableFor includeVerify).length = (HostLocalHandoff.receiverTables witness).length at bound
    exact (List.cons_getElem_drop_succ (l := HostLocalHandoff.receiverTables witness) (n := 0)
      (h := by simp only [List.length_cons] at bound; omega)).symm
  have controls := List.take_append_drop 18 ((HostLocalHandoff.receiverTables witness).drop 1)
  have words := List.take_append_drop 2 (HostLocalHandoff.resourceTables witness)
  rw [receivers, List.flatMap_cons, ← controls]
  simp only [List.flatMap_append, control_queue_silent, List.nil_append, List.drop_drop]
  rw [← words]
  simp only [List.flatMap_append]
  change _ ++ ((wordTables witness).flatMap (·.interactionsWith stateChannel.toRaw) ++
    (extraTables witness).flatMap (·.interactionsWith stateChannel.toRaw)) = _
  rw [word_queue_silent, List.nil_append]
  simp only [queueTables, List.flatMap_cons, extraTables, List.append_assoc]

/-- All three physical queue-handler specifications follow from the channel guarantees of
their own rows, independently of whether their immutable providers are fixed or allocated. -/
theorem queue_specs_of_guarantees
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (constraints : witness.Constraints)
    (bytes : (handlerTable witness).ChannelGuarantees Channels.byteChannel.toRaw)
    (words : (handlerTable witness).ChannelGuarantees wordChannel.toRaw)
    (nodes : ∀ table ∈ queueTables witness, table.ChannelGuarantees nodeChannel.toRaw) :
    ∀ table ∈ queueTables witness, table.Spec := by
  intro table member
  have present := queueTables_mem witness table member
  rcases List.mem_cons.mp member with rfl | member
  · intro r mr
    have ok := constraints _ present r mr
    have byte := bytes r mr
    have word := words r mr
    have node := nodes _ List.mem_cons_self r mr
    rw [handlerTable_component] at ok byte node word ⊢
    exact handler_spec_of_channels _ ok byte node word
  have mapped := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  simp only [List.map_drop, HostLocalHandoff.receiverTables_components] at mapped
  change table.component ∈ [(HostCallReceivers.hintLength false).component, (HostCallReceivers.hintLength true).component] at mapped
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mapped
  have nodeGuarantee := nodes table (List.mem_cons_of_mem _ member)
  have checked := constraints table present
  rcases mapped with component | component
  all_goals
    intro physical physicalMem
    have rowChecked := checked physical physicalMem
    have rowNode := nodeGuarantee physical physicalMem
    rw [component] at rowChecked rowNode ⊢
    exact HostHintLengthChip.component_spec_of_node _ _ rowChecked rowNode

/-- The installed AIR supplies all three queue-handler contracts without Memory assumptions. -/
theorem queue_specs
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (interface : ExtensionInterface (HostCallReceivers.availableFor includeVerify) resources) (store : HintQueue.Store)
    (authenticated : RecordAuthentication witness store)
    (constraints : witness.Constraints) (balanced : RecordChannels witness) :
    ∀ table ∈ queueTables witness, table.Spec := by
  exact queue_specs_of_guarantees witness constraints
    (byte_guarantees witness interface constraints balanced.byte _ (handlerTable_mem witness))
    (word_guarantees witness store authenticated balanced.word _ (handlerTable_mem witness))
    (fun t m => node_guarantees witness store authenticated balanced.node t (queueTables_mem witness t m))

/-- Once actual extra resources supply exactly the two queue endpoints, the installed AIR
orders every queue-handler occurrence. Endpoint authentication and construction remain explicit. -/
theorem queue_ordered_of_endpoints
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (interface : ExtensionInterface (HostCallReceivers.availableFor includeVerify) resources) (store : HintQueue.Store)
    (authenticated : RecordAuthentication witness store)
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    (initial final : State (ZMod p))
    (endpoints : (extraTables witness).flatMap (·.interactionsWith stateChannel.toRaw) =
      [stateChannel.pushedValue initial, stateChannel.pulledValue final]) :
    ∃ path : List (HostQueueOrder.Row (p := p)),
      path.Perm (HostQueueOrder.activeRows (queueTables witness)) ∧
      Multiset.Walk.IsWalk HostQueueOrder.edge initial final path := by
  have ledger := balanced stateChannel.toRaw (auxiliary_channel_registered image source (HostCallReceivers.availableFor includeVerify)
    resources channels HostHintReadCoverage.handler (by simp [receiver]) stateChannel.toRaw (by
      simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]))
  change BalancedInteractions (witness.interactionsWith stateChannel.toRaw) at ledger
  rw [queue_interactions, endpoints] at ledger
  exact HostQueueOrder.ordered _ (queueTables_aligned witness)
    (queue_specs witness interface store authenticated constraints (RecordChannels.of_balanced witness balanced)) initial final
    (BalancedInteractions.of_perm ledger (List.perm_append_comm ..))

/-- If all extra resources are queue-silent, complete AIR balance forces every queue-handler
table empty. This diagnoses the missing queue endpoints in the fixed record-source assembly. -/
theorem queue_rows_nil_of_silent_resources
    (witness : EnsembleWitness (ensemble image source (HostCallReceivers.availableFor includeVerify) resources channels names channelNames tableChannels))
    (interface : ExtensionInterface (HostCallReceivers.availableFor includeVerify) resources) (store : HintQueue.Store)
    (authenticated : RecordAuthentication witness store)
    (silent : ∀ component ∈ resources, stateChannel.toRaw ∉ component.circuit.channels)
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    HostQueueOrder.activeRows (queueTables witness) = [] := by
  have extra : (extraTables witness).flatMap (·.interactionsWith stateChannel.toRaw) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro table member
    apply table.interactionsWith_nil_of_channel_not_mem
    apply silent table.component
    rw [← extraTables_components witness]
    exact List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  have ledger := balanced stateChannel.toRaw (auxiliary_channel_registered image source (HostCallReceivers.availableFor includeVerify)
    resources channels HostHintReadCoverage.handler (by simp [receiver]) stateChannel.toRaw (by
      simp [HostHintReadCoverage.handler,HostHintReadChip.component,HostHintReadChip.guardedCircuit,Guarded.circuit, HostHintReadChip.circuit, circuit_norm]))
  change BalancedInteractions (witness.interactionsWith stateChannel.toRaw) at ledger
  rw [queue_interactions, extra, List.append_nil] at ledger
  exact HostQueueOrder.rows_nil_of_balanced _ (queueTables_aligned witness)
    (queue_specs witness interface store authenticated constraints (RecordChannels.of_balanced witness balanced)) ledger

/-- The fixed source registration lacks queue boundaries: all its queue handlers are necessarily
inactive under the full AIR relation, even though record-only regressions can contain active rows.
An appended block keeps this provided it has no record or queue edge. -/
theorem source_queue_rows_nil {extra : List (Component (ZMod p))}
    {names : ((HostLocalCore.tables image source ((receiver :: HostCallReceivers.available).map (·.component) ++
      (wordResources ++ (sourceResources source.host.io.hints ++ extra)))).map (·.circuit.name)).Nodup}
    {channelNames : ((HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)).map (·.name)).Nodup}
    {tableChannels : ∀ component ∈ ((receiver :: HostCallReceivers.available).map (·.component) ++
      (wordResources ++ (sourceResources source.host.io.hints ++ extra))),
      component.circuit.channels ⊆ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw :: channels)}
    (witness : EnsembleWitness (ensemble image source HostCallReceivers.available
      (sourceResources source.host.io.hints ++ extra) channels names channelNames tableChannels))
    (interface : ExtensionInterface HostCallReceivers.available (sourceResources source.host.io.hints ++ extra))
    (records : ∀ component ∈ extra,
      nodeChannel.toRaw ∉ component.circuit.channels ∧ wordChannel.toRaw ∉ component.circuit.channels)
    (queue : ∀ component ∈ extra, stateChannel.toRaw ∉ component.circuit.channels)
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels) :
    HostQueueOrder.activeRows (queueTables witness) = [] := by
  apply queue_rows_nil_of_silent_resources witness interface
    (HintQueue.ofList source.host.io.hints).1
    (source_record_authentication witness records _ (.refl _) constraints) _ constraints balanced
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
  · exact queue component added used

end SP1Clean.Soundness.HostHintReadLocal
