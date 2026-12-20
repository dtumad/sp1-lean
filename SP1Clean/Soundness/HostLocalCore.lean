module

public import SP1Clean.Soundness.ProtectedLocalCoreProjection
public import SP1Clean.Soundness.HostCallProjection
public import SP1Clean.Soundness.HostCallOrder

/-! # Local AIR with the instruction-to-host wrapper installed

The protected local assembly retains its source/final inventories, ordinary chips, and permission
provider. Its syscall component is replaced by the full-code/WRITE-read wrapper; host components
are appended before allocating the public source-check channel. State chronology projects
independently of their Memory effects and of changes to canonical data.
Auxiliary Byte requirements and State silence are static component-interface obligations.
The complete assembly separately authenticates the source, checks host execution and
accounts for the outgoing Memory ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.HostLocalCore

open Circuit Air.Flat Channels Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

@[expose] def tables (image : ProgramImage) (source : ExecutionSnapshot) (auxiliary : List (Component (ZMod p))) :=
  (ProtectedLocalCore.tables image source).set 58 HostCallLedger.producer ++ auxiliary

/-- The host wrapper replaces the syscall key; appended resources retain their own keys. -/
theorem tables_names (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) :
    (tables image source auxiliary).map (·.circuit.name) =
      ((ProtectedLocalCore.tables (p := p) image source).map (·.circuit.name)).set 58
        (HostCallLedger.producer (p := p)).circuit.name ++ auxiliary.map (·.circuit.name) := by
  simp only [tables, List.map_append, List.map_set]

/-- Complete physical protocol registry, before allocating the source assertion channel. -/
@[expose] def registry (image : ProgramImage) (source : ExecutionSnapshot)
    (channels : List (RawChannel (ZMod p))) : List (RawChannel (ZMod p)) :=
  HostCallChip.channel.toRaw :: WritePermissionProvider.channel.toRaw ::
    image.writePermissionTable.channel.toRaw ::
    (LocalCore.baseEnsemble image source).channels ++ channels

private theorem producer_channels :
    (HostCallLedger.producer (p := p)).circuit.channels =
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw,
        exitChannel.toRaw, syscallChannel.toRaw, publicValuesChannel.toRaw] ++
        [memoryChannel.toRaw, HostCallChip.channel.toRaw] := by
  change (HostCallChip.elaborated (p := p)).channelsWithGuarantees ++
    [memoryChannel.toRaw, HostCallChip.channel.toRaw] = _
  rw [HostCallChip.channelsWithGuarantees_eq]

private theorem producer_channels_subset (channel : RawChannel (ZMod p))
    (used : channel ∈ (HostCallLedger.producer (p := p)).circuit.channels) :
    channel ∈ (sp1Ensemble (p := p)).channels ∨ channel = HostCallChip.channel.toRaw := by
  rw [producer_channels] at used
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at used
  simp only [sp1Ensemble_channels, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- Install the complete physical inventory before choosing the source-check channel. -/
@[expose] def baseEnsemble (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (channels : List (RawChannel (ZMod p)))
    (names : ((tables image source auxiliary).map (·.circuit.name)).Nodup)
    (channelNames : ((registry image source channels).map (·.name)).Nodup)
    (registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry image source channels) :
    Ensemble (ZMod p) SP1PublicIO where
  tables := tables image source auxiliary
  unique_names := names
  channels := registry image source channels
  unique_channel_names := channelNames
  verifier := LocalCore.boundaryVerifier
  tables_channels := by
    intro component member channel used
    rcases List.mem_append.mp member with physical | extra
    · rcases List.mem_or_eq_of_mem_set physical with old | rfl
      · have support := ProtectedLocalCore.component_channels_subset image source component old used
        exact List.mem_cons_of_mem _ (List.mem_append_left _ support)
      · rcases producer_channels_subset channel used with core | host
        · apply List.mem_cons_of_mem _
          apply List.mem_cons_of_mem _
          apply List.mem_cons_of_mem _
          apply List.mem_append_left
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ core)))
        · exact List.mem_cons.mpr (Or.inl host)
    · exact registered component extra used
  verifier_channels := by
    intro channel used
    have known := (LocalCore.baseEnsemble image source).verifier_channels used
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ known)))

/-- Source assertions are authenticated on a channel fresh for the complete host assembly. -/
@[expose] def ensemble (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (channels : List (RawChannel (ZMod p)))
    (names : ((tables image source auxiliary).map (·.circuit.name)).Nodup)
    (channelNames : ((registry image source channels).map (·.name)).Nodup)
    (registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry image source channels) :
    Ensemble (ZMod p) SP1PublicIO :=
  (LocalSourceBoundary.checker image source).install
    (baseEnsemble image source auxiliary channels names channelNames registered)

theorem tables_length (image : ProgramImage) (source : ExecutionSnapshot) (auxiliary : List (Component (ZMod p))) :
    (tables image source auxiliary).length = 63 + auxiliary.length := by
  simp only [tables, List.length_append, List.length_set, ProtectedLocalCore.tables_length]

theorem core_component (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (index : Fin 61) :
    (tables image source auxiliary)[index.val]'(by rw [tables_length]; omega) =
      if 58 = index.val then HostCallLedger.producer else
        (ProtectedLocalCore.tables image source)[index.val]'(by rw [ProtectedLocalCore.tables_length]; omega) := by
  simp only [tables]
  rw [List.getElem_append_left (by simp only [List.length_set, ProtectedLocalCore.tables_length]; omega),
    List.getElem_set]

/-- Store protection and host installation preserve every other local component in place. -/
theorem retained_component (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (index : Fin 61)
    (outside : index.val < 25 ∨ 28 < index.val) (syscall : index.val ≠ 58) :
    (tables image source auxiliary)[index.val]'(by rw [tables_length]; omega) =
      (LocalCore.tables image source)[index.val]'(by rw [LocalCore.tables_length]; exact index.isLt) := by
  rw [core_component image source auxiliary index, ite_eq_right (Ne.symm syscall),
    ProtectedLocalCore.tables_getElem image source index.val index.isLt]
  split_ifs <;> first | omega | rfl

/-- The syscall position before installing the full-code host producer. -/
@[expose] def syscallSlot (image : ProgramImage) (source : ExecutionSnapshot) :
    TableSlot (ProtectedLocalCore.tables (p := p) image source) SyscallInstrsChip.component :=
  ⟨⟨58, by rw [ProtectedLocalCore.tables_length]; decide⟩, rfl⟩

/-- Installing the producer replaces the protected syscall in place. Appending
any host resources leaves the selected physical position unchanged. -/
@[expose] def hostCallSlot (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) :
    TableSlot (tables image source auxiliary) HostCallLedger.producer :=
  ((syscallSlot image source).setSelf HostCallLedger.producer).appendLeft auxiliary

/-- The widened syscall component retains the original instruction prefix.
Only the new HostCall channel is excluded from the per-row ledger identity. -/
theorem protectedExtension (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) :
    TableExtension (fun ch => ch ≠ HostCallChip.channel.toRaw)
      (ProtectedLocalCore.tables (p := p) image source) (tables image source auxiliary) := by
  have wrapper : (SyscallInstrsChip.component (p := p)).Strengthening HostCallLedger.producer
      (fun ch => ch ≠ HostCallChip.channel.toRaw) :=
    ⟨of_decide_eq_true rfl, rfl, fun row data data' _ => HostCallProjection.constraints_prefix row data data',
      fun ch kept row data data' _ => HostCallProjection.other_values_prefix row data data' ch kept⟩
  exact TableExtension.replace (syscallSlot image source) wrapper
    (ProtectedLocalCore.tables_lookupFree image source) auxiliary

/-- All core components can be read from the host inventory at their original offsets
following the initial-memory block. This includes the permission and syscall wrappers. -/
theorem coreExtension (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) :
    TableExtension (fun ch => ch ≠ WritePermissionProvider.channel.toRaw ∧
      ch ≠ HostCallChip.channel.toRaw) (NativeCore.afterInitialTables (p := p) image)
        (tables image source auxiliary) 3 := by
  simpa only [true_and] using (LocalCore.coreExtension (p := p) image source).trans
    ((ProtectedLocalCore.localExtension image source).trans (protectedExtension image source auxiliary))

/-- Host tables can add arbitrary Memory effects. Their Byte requirements must follow locally,
and they do not contribute CPU State edges. These are static circuit-interface properties. -/
structure AuxiliaryInterface (auxiliary : List (Component (ZMod p))) : Prop where
  byte : ∀ component ∈ auxiliary, ∀ env, component.operations.ConstraintsHold env →
    component.operations.ChannelRequirements byteChannel.toRaw env
  state : ∀ component ∈ auxiliary, stateChannel.toRaw ∉ component.circuit.channels

omit [Fact (2 ^ 25 < p)] in
/-- Static channel interfaces compose over appended physical component blocks. -/
theorem AuxiliaryInterface.append {left right : List (Component (ZMod p))}
    (first : AuxiliaryInterface left) (second : AuxiliaryInterface right) :
    AuxiliaryInterface (left ++ right) := by
  constructor
  · intro component member env checked
    rcases List.mem_append.mp member with member | member
    · exact first.byte component member env checked
    · exact second.byte component member env checked
  · intro component member
    rcases List.mem_append.mp member with member | member
    · exact first.state component member
    · exact second.state component member

omit [Fact (2 ^ 25 < p)] in
/-- Restriction and reordering preserve a component-local interface. -/
theorem AuxiliaryInterface.of_subset {left right : List (Component (ZMod p))}
    (interface : AuxiliaryInterface right) (subset : left ⊆ right) : AuxiliaryInterface left :=
  ⟨fun component member => interface.byte component (subset member),
    fun component member => interface.state component (subset member)⟩

omit [Fact (2 ^ 25 < p)] in
/-- Most host components only consume Byte checks; their declared interfaces suffice. -/
theorem AuxiliaryInterface.of_channels (auxiliary : List (Component (ZMod p)))
    (byte : ∀ component ∈ auxiliary, byteChannel.toRaw ∉ component.circuit.channelsWithRequirements)
    (state : ∀ component ∈ auxiliary, stateChannel.toRaw ∉ component.circuit.channels) :
    AuxiliaryInterface auxiliary := by
  refine ⟨?_, state⟩
  intro component member env constraints
  exact Operations.requirements_of_not_mem _ _ _
    (component.inChannelsOrRequirements_of_constraints env constraints) _ (byte component member)

private theorem protected_byte_requirements (image : ProgramImage) (source : ExecutionSnapshot)
    (component : Component (ZMod p)) (member : component ∈ ProtectedLocalCore.tables image source)
    (env : Environment (ZMod p)) (constraints : component.operations.ConstraintsHold env) :
    component.operations.ChannelRequirements byteChannel.toRaw env := by
  obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp member
  have limit : index < 63 := by simpa only [ProtectedLocalCore.tables_length] using bound
  by_cases core : index < 61
  · have projection := ProtectedLocalCore.decoration (p := p) image source ⟨index, core⟩
    have original := LocalCore.component_byte_requirements image source
      ((LocalCore.tables image source)[index]'(by rw [LocalCore.tables_length]; exact core))
      (List.getElem_mem _) env (by
        simpa only [Operations.ConstraintsHold, ← projection.constraints, ← projection.lookups] using constraints)
    apply Operations.channelRequirements_of_interactionsWith_subset _ _ _ ?_ env original
    rw [← projection.interactions byteChannel.toRaw (by simp [byteChannel, WritePermissionProvider.channel, Channel.toRaw])]
  · apply Operations.requirements_of_not_mem _ _ _
      (((ProtectedLocalCore.tables image source)[index]).inChannelsOrRequirements_of_constraints env constraints)
    rcases (show index = 61 ∨ index = 62 by omega) with rfl | rfl
    · change byteChannel.toRaw ∉ [WritePermissionProvider.channel.toRaw]
      simp [byteChannel, WritePermissionProvider.channel, Channel.toRaw]
    · change byteChannel.toRaw ∉ [image.writePermissionTable.channel.toRaw]
      simp [byteChannel, StaticTable.channel, ProgramImage.writePermissionTable, StaticTable.ofRows, Channel.toRaw]

/-- Every physical Byte provider proves its own local requirement. -/
theorem component_byte_requirements (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (interface : AuxiliaryInterface auxiliary)
    (component : Component (ZMod p))
    (member : component ∈ tables image source auxiliary)
    (env : Environment (ZMod p)) (constraints : component.operations.ConstraintsHold env) :
    component.operations.ChannelRequirements byteChannel.toRaw env := by
  rcases List.mem_append.mp member with core | extra
  · rcases List.mem_or_eq_of_mem_set core with original | rfl
    · exact protected_byte_requirements image source component original env constraints
    · apply Operations.requirements_of_not_mem _ _ _
        (HostCallLedger.producer.inChannelsOrRequirements_of_constraints env constraints)
      change byteChannel.toRaw ∉ [memoryChannel.toRaw, HostCallChip.channel.toRaw]
      simp [byteChannel, memoryChannel, HostCallChip.channel, Channel.toRaw]
  · exact interface.byte component extra env constraints

private theorem suffix_components (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) :
    (tables image source auxiliary).drop 61 = WritePermissionProvider.component image ::
      WritePermissionProvider.membershipComponent image :: auxiliary := by
  have suffix : (ProtectedLocalCore.tables (p := p) image source).drop 61 =
      [WritePermissionProvider.component image,
        WritePermissionProvider.membershipComponent image] := by
    rw [ProtectedLocalCore.tables, List.drop_left' (by
      simp only [List.length_set, LocalCore.tables_length])]
  rw [tables, List.drop_append_of_le_length (by
    simp only [List.length_set, ProtectedLocalCore.tables_length]; omega),
    List.drop_set_of_lt (by decide), suffix]
  rfl

private theorem component_width_eq (image : ProgramImage) (source : ExecutionSnapshot)
    (auxiliary : List (Component (ZMod p))) (index : Fin 61) (unchanged : 58 ≠ index.val) :
    ((LocalCore.tables (p := p) image source)[index.val]'(by rw [LocalCore.tables_length]; exact index.isLt)).width =
      ((tables image source auxiliary)[index.val]'(by rw [tables_length]; omega)).width := by
  rw [core_component, ite_eq_right unchanged]
  exact (ProtectedLocalCore.decoration image source index).width

variable {image : ProgramImage} {source : ExecutionSnapshot}
  {auxiliary : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}
  {names : ((tables image source auxiliary).map (·.circuit.name)).Nodup}
  {channelNames : ((registry (p := p) image source channels).map (·.name)).Nodup}
  {registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry image source channels}

variable {tableChannels : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry image source channels}

/-- The actual host tables after the local and permission components. -/
@[expose] def auxiliaryTables (witness : EnsembleWitness (ensemble image source auxiliary channels names channelNames tableChannels)) :=
  witness.tables.drop 63

/-- The public offset used by the physical exporter is exactly the length
of the protected registry, including both permission providers. -/
theorem auxiliaryTables_eq (witness : EnsembleWitness
    (ensemble image source auxiliary channels names channelNames tableChannels)) :
    auxiliaryTables witness =
      witness.tables.drop (ProtectedLocalCore.tables (p := p) image source).length := by
  simp only [auxiliaryTables, ProtectedLocalCore.tables_length]

/-- Auxiliary tables retain the exact registered component inventory and order. -/
theorem auxiliaryTables_components (witness : EnsembleWitness
    (ensemble image source auxiliary channels names channelNames tableChannels)) :
    (auxiliaryTables witness).map (·.component) = auxiliary := by
  rw [auxiliaryTables_eq, List.map_drop, witness.tables_map_component]
  change ((ProtectedLocalCore.tables image source).set 58 HostCallLedger.producer ++ auxiliary).drop _ = _
  exact List.drop_left' (by rw [List.length_set])

-- Keep elaboration from enumerating the protected tables to infer the implicit inventory.
attribute [local irreducible] tables

/-- A physical witness for the installed host inventory and its public source-check verifier. -/
abbrev Witness := EnsembleWitness (ensemble image source auxiliary channels names channelNames registered)

variable (witness : Witness (image := image) (source := source)
  (auxiliary := auxiliary) (channels := channels) (names := names) (channelNames := channelNames) (registered := registered))

/-- The automatically separated source-check channel for this complete physical inventory. -/
abbrev sourceChannel := (LocalSourceBoundary.checker (p := p) image source).channel
  (baseEnsemble image source auxiliary channels names channelNames registered)

/-- Balance authenticates the same complete source contract as the local execution assembly. -/
theorem source_balanced_iff :
    witness.BalancedChannel (sourceChannel (names := names) (channelNames := channelNames) (registered := registered) (channels := channels)) ↔
      LocalSourceBoundary.Spec image source witness.publicInput := by
  apply Iff.trans ?_ ((LocalSourceBoundary.checker image source).program_balanced_iff
    (baseEnsemble image source auxiliary channels names channelNames registered) witness.publicInput witness.data |>.trans ?_)
  · exact (congrArg BalancedInteractions
      ((LocalSourceBoundary.checker image source).installed_check_interactions
        (ens := baseEnsemble image source auxiliary channels names channelNames registered) witness)).to_iff
  · rw [LocalSourceBoundary.checks_iff]

/-- Compose the permission and host stages before reading any witness cells. -/
theorem localExtension :
    TableExtension (fun ch => ch ≠ WritePermissionProvider.channel.toRaw ∧ ch ≠ HostCallChip.channel.toRaw)
      (LocalCore.ensemble (p := p) image source).tables
      (ensemble image source auxiliary channels names channelNames registered).tables :=
  (ProtectedLocalCore.localExtension image source).trans (protectedExtension image source auxiliary)

/-- Keep each original component's physical prefix and derive its canonical data from those rows. -/
@[expose] def localWitness : EnsembleWitness (LocalCore.ensemble (p := p) image source) :=
  TableExtension.project localExtension witness

@[simp] theorem localWitness_publicInput : (localWitness witness).publicInput = witness.publicInput := rfl

/-- Non-wrapper components retain every complete physical row under their original interpretation. -/
theorem localWitness_table (index : Fin 61) (unchanged : 58 ≠ index.val) :
    ((localWitness witness).tables[index.val]'(by
      rw [← (localWitness witness).same_length]
      change index.val < (LocalCore.tables (p := p) image source).length
      rw [LocalCore.tables_length]; exact index.isLt)).table =
      (witness.tables[index.val]'(by
        rw [← witness.same_length]; change index.val < (tables image source auxiliary).length
        rw [tables_length]; omega)).table :=
  witness.projectPrefix_getElem_rows_of_width_eq localExtension.length
    (fun i => (localExtension.slot i).width) (fun i => (localExtension.slot i).fixed)
    ⟨index.val, by
      change index.val < (LocalCore.tables (p := p) image source).length
      rw [LocalCore.tables_length]; exact index.isLt⟩
    (component_width_eq image source auxiliary index unchanged)

theorem localWitness_constraints (constraints : witness.Constraints) : (localWitness witness).Constraints :=
  TableExtension.constraints localExtension witness constraints

private theorem base_channel_registered (channel : RawChannel (ZMod p))
    (member : channel ∈ (LocalCore.baseEnsemble image source).channels) :
    channel ∈ (baseEnsemble image source auxiliary channels names channelNames registered).channels :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ member)))

/-- Registered base channels retain their actual public-verifier ledger after physical projection. -/
theorem localWitness_verifier_interactions (channel : RawChannel (ZMod p))
    (member : channel ∈ (LocalCore.baseEnsemble image source).channels) :
    (localWitness witness).verifierInteractionsWith channel = witness.verifierInteractionsWith channel := by
  change (LocalCore.ensemble (p := p) image source).verifierOperations.interactionValuesWith channel
    (localWitness witness).data.publicEnvironment =
      (ensemble image source auxiliary channels names channelNames registered).verifierOperations.interactionValuesWith channel
        witness.data.publicEnvironment
  change ((LocalSourceBoundary.checker image source).install (LocalCore.baseEnsemble image source)).verifierOperations.interactionValuesWith channel
    (localWitness witness).data.publicEnvironment =
      ((LocalSourceBoundary.checker image source).install (baseEnsemble image source auxiliary channels names channelNames registered)).verifierOperations.interactionValuesWith channel
        witness.data.publicEnvironment
  rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ member,
    PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ (base_channel_registered channel member)]
  exact Operations.interactionValuesWith_congr rfl

private theorem permission_tables_silent (channel : RawChannel (ZMod p))
    (notMembership : channel ≠ image.writePermissionTable.channel.toRaw)
    (notPermission : channel ≠ WritePermissionProvider.channel.toRaw) :
    ((witness.tables.drop 61).take 2).flatMap (·.interactionsWith channel) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro table member
  have mapped := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [List.map_take, List.map_drop, witness.tables_map_component] at mapped
  change table.component ∈ ((tables image source auxiliary).drop 61).take 2 at mapped
  rw [suffix_components] at mapped
  change table.component ∈ [WritePermissionProvider.component image,
    WritePermissionProvider.membershipComponent image] at mapped
  apply table.interactionsWith_nil_of_channel_not_mem
  rcases List.mem_cons.mp mapped with same | extra
  · rw [same]
    change channel ∉ [image.writePermissionTable.channel.toRaw, WritePermissionProvider.channel.toRaw]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notMembership, notPermission⟩
  · rw [List.mem_singleton.mp extra]
    change channel ∉ [image.writePermissionTable.channel.toRaw]
    simpa only [List.mem_singleton] using notMembership

/-- The complete ledger on an original channel consists of the projected local
ledger followed by all actual host occurrences, including disabled rows. -/
theorem localWitness_interactions (channel : RawChannel (ZMod p))
    (channelRegistered : channel ∈ (LocalCore.baseEnsemble image source).channels)
    (notCall : channel ≠ HostCallChip.channel.toRaw) (notPermission : channel ≠ WritePermissionProvider.channel.toRaw) :
    witness.interactionsWith channel = (localWitness witness).interactionsWith channel ++
      (auxiliaryTables witness).flatMap (·.interactionsWith channel) := by
  have notMembership := ProtectedLocalCore.old_channel_ne_membership channel
    (List.mem_append_left _ channelRegistered)
  have physical := TableExtension.ledger (old := LocalCore.ensemble image source)
    localExtension witness channel ⟨notPermission, notCall⟩
  change (localWitness witness).tables.flatMap (·.interactionsWith channel) =
    (witness.tables.take (LocalCore.tables image source).length).flatMap (·.interactionsWith channel) at physical
  rw [LocalCore.tables_length] at physical
  have split := congrArg (List.flatMap (fun table : Table (ZMod p) => table.interactionsWith channel))
    (List.take_append_drop (61 + 2) witness.tables)
  rw [List.take_add, List.flatMap_append, List.flatMap_append,
    permission_tables_silent witness channel notMembership notPermission, List.append_nil] at split
  simp only [EnsembleWitness.interactionsWith, EnsembleWitness.toTables, Tables.interactionsWith]
  rw [localWitness_verifier_interactions witness channel channelRegistered, physical, List.append_assoc]
  exact congrArg (witness.verifierInteractionsWith channel ++ ·) split.symm

/-- Channels unaffected by the wrappers and host tables retain the local ledger. -/
theorem localWitness_other (channel : RawChannel (ZMod p))
    (channelRegistered : channel ∈ (LocalCore.baseEnsemble image source).channels)
    (notCall : channel ≠ HostCallChip.channel.toRaw) (notPermission : channel ≠ WritePermissionProvider.channel.toRaw)
    (silent : ∀ component ∈ auxiliary, channel ∉ component.circuit.channels) :
    (localWitness witness).interactionsWith channel = witness.interactionsWith channel := by
  have empty : (auxiliaryTables witness).flatMap (·.interactionsWith channel) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro table member
    apply table.interactionsWith_nil_of_channel_not_mem
    apply silent table.component
    rw [← auxiliaryTables_components witness]
    exact List.mem_map_of_mem member
  rw [localWitness_interactions witness channel channelRegistered notCall notPermission, empty, List.append_nil]

/-- Host effects preserve the complete State ledger, including every repeated or disabled edge. -/
theorem localWitness_state (interface : AuxiliaryInterface auxiliary) :
    (localWitness witness).interactionsWith stateChannel.toRaw = witness.interactionsWith stateChannel.toRaw :=
  localWitness_other witness stateChannel.toRaw (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])
    (by simp [stateChannel, HostCallChip.channel, Channel.toRaw])
    (by simp [stateChannel, WritePermissionProvider.channel, Channel.toRaw]) interface.state

/-- The full Program ledger survives when auxiliary host components do not emit fetches. -/
theorem localWitness_program
    (silent : ∀ component ∈ auxiliary, programChannel.toRaw ∉ component.circuit.channels) :
    (localWitness witness).interactionsWith programChannel.toRaw = witness.interactionsWith programChannel.toRaw :=
  localWitness_other witness programChannel.toRaw (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])
    (by simp [programChannel, HostCallChip.channel, Channel.toRaw])
    (by simp [programChannel, WritePermissionProvider.channel, Channel.toRaw]) silent

/-- Fixed snapshot membership retains its physical rows and complete private ledger. -/
theorem localWitness_membership (channel : RawChannel (ZMod p))
    (known : channel ∈ SnapshotMemoryEnsemble.membershipChannels source.sail.memorySnapshot)
    (silent : ∀ component ∈ auxiliary, channel ∉ component.circuit.channels) :
    (localWitness witness).interactionsWith channel = witness.interactionsWith channel := by
  simp only [SnapshotMemoryEnsemble.membershipChannels, List.mem_cons,
    List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  all_goals
    apply localWitness_other witness _ (by simp [LocalCore.baseEnsemble])
    · simp [StaticTable.channel, InitialMemoryLookup.membership, MemorySnapshot.registerTable,
        StaticTable.ofRows, HostCallChip.channel, Channel.toRaw]
    · simp [StaticTable.channel, InitialMemoryLookup.membership, MemorySnapshot.registerTable,
        StaticTable.ofRows, WritePermissionProvider.channel, Channel.toRaw]
    · exact silent

/-- Transfer Byte guarantees at the projected canonical data; Byte balance need not project. -/
theorem localWitness_byte_of_guarantees
    (byte : ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw) :
    ∀ table ∈ (localWitness witness).tables,
      table.ChannelGuarantees byteChannel.toRaw := by
  intro table member
  rw [Table.channelGuarantees_iff_forall]
  intro interaction emitted
  have kept : interaction ∈ (localWitness witness).tables.flatMap (·.interactionsWith byteChannel.toRaw) :=
    List.mem_flatMap.mpr ⟨table, member, emitted⟩
  have ledger := TableExtension.ledger (old := LocalCore.ensemble image source)
    localExtension witness byteChannel.toRaw (by
      simp [byteChannel, WritePermissionProvider.channel, HostCallChip.channel, Channel.toRaw])
  rw [show (localWitness witness).tables.flatMap (·.interactionsWith byteChannel.toRaw) = _ from ledger] at kept
  obtain ⟨t, ht, used⟩ := List.mem_flatMap.mp kept
  have h := (t.channelGuarantees_iff_forall _).mp (byte t (List.mem_of_mem_take ht)) interaction used
  have channel := table.channel_eq_of_mem_interactionsWith emitted
  rcases interaction with ⟨declared, mult, msg⟩
  cases channel
  exact h

/-- Public Byte guarantees also transport through the actual verifier ledger. -/
theorem localWitness_verifier_byte
    (byte : (ensemble image source auxiliary channels names channelNames registered).VerifierChannelGuarantees
      witness.data byteChannel.toRaw) :
    (LocalCore.ensemble (p := p) image source).VerifierChannelGuarantees
      (localWitness witness).data byteChannel.toRaw := by
  rw [EnsembleWitness.verifierChannelGuarantees_iff_forall] at byte ⊢
  intro interaction member
  have kept := byte interaction (by
    rw [← localWitness_verifier_interactions witness byteChannel.toRaw (by simp [LocalCore.baseEnsemble, sp1Ensemble_channels])]
    exact member)
  have channel := EnsembleWitness.channel_eq_of_mem_interactionsWith
    (EnsembleWitness.mem_interactionsWith.mpr (Or.inl member))
  rcases interaction with ⟨declared, mult, msg⟩
  cases channel
  exact kept

/-- Public boundary emissions supply their own requirements, independently of witness acceptance. -/
theorem verifier_requirements (env : Environment (ZMod p)) :
    (ensemble image source auxiliary channels names channelNames registered).verifierOperations.FullRequirements env := by
  change (LocalCore.boundaryVerifier.andThen ((LocalSourceBoundary.checker image source).program
    (baseEnsemble image source auxiliary channels names channelNames registered))).circuitOperations.FullRequirements env
  rw [Verifier.Program.andThen_requirements]
  exact ⟨LocalCore.boundaryVerifier_requirements env, Verifier.checkZeros_requirements _ _ _⟩

/-- Byte closure includes the public verifier and every physical table separately. -/
theorem byte_guarantees (interface : AuxiliaryInterface auxiliary) (constraints : witness.Constraints)
    (balanced : witness.BalancedChannel byteChannel.toRaw) :
    (ensemble image source auxiliary channels names channelNames registered).VerifierChannelGuarantees
      witness.data byteChannel.toRaw ∧
      ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw := by
  apply witness.channelGuarantees_of_component_requirements byteChannel.toRaw constraints balanced
  · intro data interaction emitted _
    exact verifier_requirements _ interaction emitted
  · exact component_byte_requirements image source auxiliary interface

/-- Physical Byte guarantees inherited from the complete assembly's own closure. -/
theorem localWitness_byte (interface : AuxiliaryInterface auxiliary) (constraints : witness.Constraints)
    (balanced : witness.BalancedChannel byteChannel.toRaw) :
    ∀ table ∈ (localWitness witness).tables,
      table.ChannelGuarantees byteChannel.toRaw :=
  localWitness_byte_of_guarantees witness (byte_guarantees witness interface constraints balanced).2

/-- Chronology uses actual verifier/physical Byte guarantees, source-check balance and State balance. -/
theorem orderingChannels_of_guarantees (interface : AuxiliaryInterface auxiliary)
    (verifierByte : (ensemble image source auxiliary channels names channelNames registered).VerifierChannelGuarantees
      witness.data byteChannel.toRaw)
    (byte : ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw)
    (sourceChecks : witness.BalancedChannel (sourceChannel (names := names) (channelNames := channelNames) (registered := registered) (channels := channels)))
    (state : witness.BalancedChannel stateChannel.toRaw) : LocalCore.OrderingChannels (localWitness witness) := by
  refine ⟨localWitness_verifier_byte witness verifierByte, localWitness_byte_of_guarantees witness byte, ?_, ?_⟩
  · exact (LocalCore.source_balanced_iff (localWitness witness)).mpr ((source_balanced_iff witness).mp sourceChecks)
  · change BalancedInteractions ((localWitness witness).interactionsWith stateChannel.toRaw)
    rw [localWitness_state witness interface]
    exact state

/-- The complete assembly supplies all chronology evidence through its own constraints and balance. -/
theorem orderingChannels (interface : AuxiliaryInterface auxiliary) (constraints : witness.Constraints)
    (balanced : witness.BalancedChannels) : LocalCore.OrderingChannels (localWitness witness) := by
  have byte := byte_guarantees witness interface constraints (balanced _ (by
    simp [ensemble, PublicVerifier.install, baseEnsemble, registry, LocalCore.baseEnsemble, sp1Ensemble_channels]))
  exact orderingChannels_of_guarantees witness interface byte.1 byte.2
    (balanced _ (List.mem_append_right _ (List.mem_singleton_self _)))
    (balanced _ (by simp [ensemble, PublicVerifier.install, baseEnsemble, registry, LocalCore.baseEnsemble, sp1Ensemble_channels]))

/-- Reuse the exhaustive CPU walk at the same public endpoints and actual host canonical data. -/
theorem executionRows_ordered_of_orderingChannels
    (constraints : witness.Constraints) (ordering : LocalCore.OrderingChannels (localWitness witness)) :
    ∃ ordered : List (NativeCore.ExecutionRow p), ordered.Perm (LocalCore.executionRows (localWitness witness)) ∧
      Multiset.Walk.IsWalk (NativeCore.ExecutionRow.canonEdge witness.data)
        (initialBoundaryStateMessage witness.publicInput) (finalBoundaryStateMessage witness.publicInput) ordered := by
  have edge : NativeCore.ExecutionRow.canonEdge (localWitness witness).data =
      NativeCore.ExecutionRow.canonEdge witness.data := by
    exact funext fun row => row.canonEdge_setData _ _
  have publicEq : (localWitness witness).publicInput = witness.publicInput := rfl
  simpa only [edge, publicEq] using LocalCore.executionRows_ordered_of_orderingChannels (localWitness witness)
    (localWitness_constraints witness constraints) ordering

/-- An exhaustive CPU walk retains every host-call instruction and all host RAM effects. -/
theorem executionRows_ordered (interface : AuxiliaryInterface auxiliary) (constraints : witness.Constraints)
    (balanced : witness.BalancedChannels) :
    ∃ ordered : List (NativeCore.ExecutionRow p), ordered.Perm (LocalCore.executionRows (localWitness witness)) ∧
      Multiset.Walk.IsWalk (NativeCore.ExecutionRow.canonEdge witness.data)
        (initialBoundaryStateMessage witness.publicInput) (finalBoundaryStateMessage witness.publicInput) ordered :=
  executionRows_ordered_of_orderingChannels witness constraints (orderingChannels witness interface constraints balanced)

/-- Attaching the source check preserves the physical host slot. -/
@[expose] def installedHostSlot :
    TableSlot (ensemble image source auxiliary channels names channelNames registered).tables
      HostCallLedger.producer :=
  hostCallSlot image source auxiliary

/-- The installed syscall wrapper's actual physical table. -/
@[expose] def hostCallTable : Table (ZMod p) :=
  installedHostSlot.table witness

theorem hostCallTable_component : (hostCallTable witness).component = HostCallLedger.producer :=
  installedHostSlot.table_component witness

theorem hostCallTable_mem : hostCallTable witness ∈ witness.tables :=
  installedHostSlot.table_mem witness

/-- The ECALL projection keeps precisely the original instruction column prefix. -/
theorem hostCallTable_originalRows :
    (LocalCore.systemTable (localWitness witness) 3).table =
      (hostCallTable witness).table.map (·.extract 0 (SyscallInstrsChip.component (p := p)).width) := rfl

/-- The active instruction inventory is decoded from the same actual rows, including padding. -/
theorem hostCallTable_projection :
    ((HostCallLedger.activeRows (hostCallTable witness) witness.data).map HostCallLedger.input) =
      activeSystemRows (LocalCore.systemTable (localWitness witness) 3)
        (syscallInstrsRow (localWitness witness).data) (·.is_real) := by
  have rows : (LocalCore.systemTable (localWitness witness) 3).table =
      (hostCallTable witness).table.map (·.extract 0 (SyscallInstrsChip.component (p := p)).width) := by
    exact hostCallTable_originalRows witness
  simp only [HostCallLedger.activeRows, activeSystemRows, rows,
    List.map_map, List.filter_map, Function.comp_def]
  have decode (row : Array (ZMod p)) :
      syscallInstrsRow (localWitness witness).data (row.extract 0 (SyscallInstrsChip.component (p := p)).width) =
        (HostCallLedger.input (Environment.fromArray row witness.data)) :=
    HostCallProjection.input_prefix row witness.data (localWitness witness).data
  simp only [decode]
  congr 1
  apply List.filter_congr
  intro row _
  exact decide_eq_decide.mpr Iff.rfl

/-- Host-call clock uniqueness follows from CPU chronology on the actual projected rows. -/
theorem hostCalls_clocks_nodup_of_orderingChannels
    (constraints : witness.Constraints) (ordering : LocalCore.OrderingChannels (localWitness witness)) :
    ((HostCallLedger.calls (hostCallTable witness) witness.data).map HostCallLedger.clock).Nodup :=
  LocalCore.hostCalls_clocks_nodup_of_orderingChannels (localWitness witness)
    (localWitness_constraints witness constraints) ordering
    (hostCallTable witness) witness.data (hostCallTable_projection witness)

/-- Distinct wrapper call clocks follow from the extended AIR's own constraints and balance. -/
theorem hostCalls_clocks_nodup (interface : AuxiliaryInterface auxiliary) (constraints : witness.Constraints)
    (balanced : witness.BalancedChannels) :
    ((HostCallLedger.calls (hostCallTable witness) witness.data).map HostCallLedger.clock).Nodup :=
  hostCalls_clocks_nodup_of_orderingChannels witness constraints (orderingChannels witness interface constraints balanced)

end SP1Clean.Soundness.HostLocalCore
