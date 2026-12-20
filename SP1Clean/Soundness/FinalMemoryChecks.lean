module

public import SP1Clean.Soundness.FinalMemoryReceipts
import SP1Clean.Soundness.FinalMemoryChangeCoverage
public import SP1Clean.Native.Operations.FinalRegisterCheck
public import SP1Clean.Native.Operations.FinalRamCheck
public import SP1Clean.Native.Operations.FinalMemoryChangeBoundary
public import ToClean.Air.TableSlot
public import ToClean.Air.LookupFree
import ToClean.Circuit.SubcircuitProjection

/-! # Physical assembly of complete target Memory checks

The original three ordered final tables are retained, with their full-record receipts. Two
target-check tables consume those receipts and contribute selected tagged changes. The verifier
owns the canonical change demand. Auxiliary tables supply execution Memory and Byte resources;
their static interface keeps both membership channels and three receipt channels private. Fixed
providers retain every register and normalized RAM interval, independently of sparse receipt demand.

`FinalMemoryEnsemble.records` remains the decoder of the final inventory. Forgetting the closed
verifier below is only a physical proof view: no full balance is asserted for that view.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.FinalMemoryChecks

open Circuit Air.Flat Channels Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Private fixed membership channels for the complete target snapshot. -/
@[expose] def membershipChannels (target : MemorySnapshot) : List (RawChannel (ZMod p)) :=
  [(FinalRegisterValue.membership target).channel.toRaw,
   (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").channel.toRaw]

/-- Value/selection subcircuits and both fixed membership providers, in their registered physical order. -/
@[expose] def checkTables (target : MemorySnapshot) : List (Component (ZMod p)) :=
  [{ circuit := FinalRegisterCheck.circuit target, generation := FinalRegisterCheck.generation target, Assumptions := (FinalRegisterCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }, { circuit := FinalRamCheck.circuit target, generation := FinalRamCheck.generation target, Assumptions := (FinalRamCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h },
   (FinalRegisterValue.membership target).component
      (FinalRegisterValue.membership_height_lt_uint64 target), (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").component
      (InitialMemoryLookup.membership_height_lt_uint64 target.memory "sp1.native.target_memory")]

/-- The seven boundary components have distinct names for every target snapshot. -/
theorem empty_unique_names (target : MemorySnapshot) :
    (((FinalMemoryEnsemble.inventory (p := p)).views.map TransitionView.component ++
      (checkTables (p := p) target ++ [])).map
        (fun component : Component (ZMod p) => component.circuit.name)).Nodup :=
by
  simp only [checkTables, List.map_append, List.map_cons, List.map_nil,
    StaticTable.component, StaticTable.provider, FinalRegisterValue.membership, InitialMemoryLookup.membership]
  exact of_decide_eq_true rfl

/-- Complete registry of the boundary's fixed channels, followed by explicit auxiliary channels. -/
abbrev registry (target : MemorySnapshot) (channels : List (RawChannel (ZMod p))) :=
  (OrderedBoundary.channel OrderedFinalProvider.channelName).toRaw ::
    byteChannel.toRaw :: memoryChannel.toRaw ::
    (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").channel.toRaw ::
    (FinalRegisterValue.membership target).channel.toRaw ::
    (FinalMemoryValue.channel false).toRaw :: (FinalMemoryValue.channel true).toRaw ::
    FinalMemoryChange.channel.toRaw :: channels

private theorem checkTables_channels (target : MemorySnapshot) (component : Component (ZMod p))
    (member : component ∈ checkTables target) : component.circuit.channels ⊆ registry target [] := by
  simp only [checkTables, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · change [(FinalRegisterValue.membership target).channel.toRaw,
      (FinalMemoryValue.channel false).toRaw] ++
      [(FinalMemoryValue.channel false).toRaw, FinalMemoryChange.channel.toRaw] ⊆ _
    simp [registry]
  · simp only [GeneralFormalCircuit.channels, FinalRamCheck.circuit,
      FinalRamCheck.activeCircuit, FinalRamValue.circuit, circuit_norm,
      List.subset_def, List.mem_append,
      List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false, registry]
    aesop
  · change [(FinalRegisterValue.membership target).channel.toRaw] ⊆ _
    simp [registry]
  · change [(InitialMemoryLookup.membership target.memory (2 ^ 48)
      "sp1.native.target_memory").channel.toRaw] ⊆ _
    simp [registry]

/-- Receipt-bearing finalizers with target checks and their fixed membership providers installed. -/
@[expose, reducible] def base (target : MemorySnapshot) (auxiliary : List (Component (ZMod p)))
    (channels : List (RawChannel (ZMod p)))
    (names : (((FinalMemoryEnsemble.inventory (p := p)).views.map TransitionView.component ++
      (checkTables (p := p) target ++ auxiliary)).map
        (fun component : Component (ZMod p) => component.circuit.name)).Nodup)
    (channelNames : ((registry target channels).map (·.name)).Nodup := by
      first
      | assumption
      | simp only [FinalMemoryChecks.registry, OrderedBoundary.channel, OrderedFinalProvider.channelName,
        Channel.toRaw_name, StaticTable.channel, FinalRegisterValue.membership,
        MemorySnapshot.registerTable, StaticTable.ofRows, InitialMemoryLookup.membership,
        FinalMemoryValue.channel, FinalMemoryChange.channel, List.map_cons, List.map_nil]
        exact of_decide_eq_true rfl)
    (registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry target channels := by
      first | assumption | simp) :
    Ensemble (ZMod p) unit :=
  FinalMemoryReceipts.ensemble (checkTables target ++ auxiliary) (registry target channels).tail
    names channelNames (by
      intro component member channel used
      change channel ∈ registry target channels
      rcases List.mem_append.mp member with finals | checks
      · obtain ⟨view, viewMember, rfl⟩ := List.mem_map.mp finals
        change view ∈ [FinalMemoryEnsemble.viewFor .registers,
          FinalMemoryEnsemble.viewFor .ram, FinalMemoryEnsemble.viewFor .terminal] at viewMember
        simp only [List.mem_cons, List.not_mem_nil, or_false] at viewMember
        rcases viewMember with rfl | rfl | rfl <;>
          have support := FinalMemoryEnsemble.view_channels_subset _ used <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at support <;>
          rcases support with rfl | rfl | rfl <;> simp [registry]
      · rcases List.mem_append.mp checks with check | other
        · have support := checkTables_channels target component check used
          simp only [registry, List.mem_cons, List.not_mem_nil, or_false] at support ⊢
          tauto
        · exact registered component other used)
    (by simp [registry]) (by simp [registry])

/-- The complete canonical change inventory is invoked exactly once by the verifier. -/
@[expose] def ensemble (source target : MemorySnapshot) (auxiliary : List (Component (ZMod p)))
    (channels : List (RawChannel (ZMod p)))
    (names : (((FinalMemoryEnsemble.inventory (p := p)).views.map TransitionView.component ++
      (checkTables (p := p) target ++ auxiliary)).map
        (fun component : Component (ZMod p) => component.circuit.name)).Nodup)
    (channelNames : ((registry target channels).map (·.name)).Nodup := by
      first
      | assumption
      | simp only [FinalMemoryChecks.registry, OrderedBoundary.channel, OrderedFinalProvider.channelName,
        Channel.toRaw_name, StaticTable.channel, FinalRegisterValue.membership,
        MemorySnapshot.registerTable, StaticTable.ofRows, InitialMemoryLookup.membership,
        FinalMemoryValue.channel, FinalMemoryChange.channel, List.map_cons, List.map_nil]
        exact of_decide_eq_true rfl)
    (registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry target channels := by
      first | assumption | simp) :
    Ensemble (ZMod p) unit :=
  (FinalMemoryChangeBoundary.closed source target).install (base target auxiliary channels names channelNames registered) (by
    change (FinalMemoryChangeBoundary.closed source target).circuit.channels ⊆ registry target channels
    simp [FinalMemoryChangeBoundary.closed, FinalMemoryChangeBoundary.circuit, registry, circuit_norm, List.subset_def, List.mem_replicate]
    aesop)

/-- The concrete prefix is a proved view of the existing finalizer/check registrations. -/
theorem tables_eq (source target : MemorySnapshot) (auxiliary : List (Component (ZMod p)))
    (channels : List (RawChannel (ZMod p)))
    (names : (((FinalMemoryEnsemble.inventory (p := p)).views.map TransitionView.component ++
      (checkTables (p := p) target ++ auxiliary)).map
        (fun component : Component (ZMod p) => component.circuit.name)).Nodup)
    {channelNames : ((registry target channels).map (·.name)).Nodup}
    {registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry target channels} :
    (ensemble source target auxiliary channels names channelNames registered).tables =
      [{ circuit := FinalMemoryReceipt.circuit false OrderedFinalProvider.registerCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRegisterProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.registerCircuit.Assumptions },
       { circuit := FinalMemoryReceipt.circuit true OrderedFinalProvider.ramCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRamProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.ramCircuit.Assumptions },
       (FinalMemoryEnsemble.viewFor .terminal).component,
       { circuit := FinalRegisterCheck.circuit target, generation := FinalRegisterCheck.generation target, Assumptions := (FinalRegisterCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }, { circuit := FinalRamCheck.circuit target, generation := FinalRamCheck.generation target, Assumptions := (FinalRamCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h },
       (FinalRegisterValue.membership target).component
      (FinalRegisterValue.membership_height_lt_uint64 target), (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").component
      (InitialMemoryLookup.membership_height_lt_uint64 target.memory "sp1.native.target_memory")] ++ auxiliary := rfl

variable {source target : MemorySnapshot} {auxiliary : List (Component (ZMod p))}
  {channels : List (RawChannel (ZMod p))}
variable {names : (((FinalMemoryEnsemble.inventory (p := p)).views.map TransitionView.component ++
      (checkTables (p := p) target ++ auxiliary)).map
        (fun component : Component (ZMod p) => component.circuit.name)).Nodup}

variable {channelNames : ((registry (p := p) target channels).map (·.name)).Nodup}
variable {registered : ∀ component ∈ auxiliary, component.circuit.channels ⊆ registry target channels}

/-- The target validators and fixed membership providers are lookup-free: the providers' fixed
columns hold the target snapshot. -/
theorem checkTables_lookupFree (target : MemorySnapshot) :
    LookupFree (checkTables (p := p) target) := by
  simp only [checkTables, LookupFree.cons_iff, LookupFree.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Component.lookups_eq, Component.rowOperations, FinalRegisterCheck.circuit,
      Guarded.circuit]
    exact Guarded.main_lookups _ _ _ _
  · simp only [Component.lookups_eq, Component.rowOperations, FinalRamCheck.circuit,
      Guarded.circuit]
    exact Guarded.main_lookups _ _ _ _
  all_goals simp [StaticTable.component, StaticTable.provider, Component.lookups_eq,
    Component.rowOperations, circuit_norm]

/-- The boundary inventory is lookup-free; retaining its rows preserves constraints even when
selecting these seven tables changes canonical prover data. -/
theorem tables_lookupFree :
    LookupFree (ensemble (p := p) source target [] [] (empty_unique_names target)).tables := by
  rw [tables_eq, List.append_nil]
  refine LookupFree.cons ?_ (LookupFree.cons ?_ (LookupFree.cons
    (FinalMemoryEnsemble.view_lookups .terminal) (checkTables_lookupFree target)))
  · change ((FinalMemoryReceipt.circuit _ _).instantiate.operations 0).lookups = []
    rw [FinalMemoryReceipt.lookups]
    exact FinalMemoryEnsemble.view_lookups .registers
  · change ((FinalMemoryReceipt.circuit _ _).instantiate.operations 0).lookups = []
    rw [FinalMemoryReceipt.lookups]
    exact FinalMemoryEnsemble.view_lookups .ram

/-- Receipt-bearing register finalizer at its preserved position. -/
@[expose] def registerFinalSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    { circuit := FinalMemoryReceipt.circuit false OrderedFinalProvider.registerCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRegisterProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.registerCircuit.Assumptions } where
  index := ⟨0, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- Receipt-bearing RAM finalizer at its preserved position. -/
@[expose] def ramFinalSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    { circuit := FinalMemoryReceipt.circuit true OrderedFinalProvider.ramCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRamProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.ramCircuit.Assumptions } where
  index := ⟨1, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- The existing final-order terminal, with no value receipt. -/
@[expose] def terminalSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    (FinalMemoryEnsemble.viewFor .terminal).component where
  index := ⟨2, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- The target-register consumer is selected from the original physical inventory. -/
@[expose] def registerSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    { circuit := FinalRegisterCheck.circuit target, generation := FinalRegisterCheck.generation target, Assumptions := (FinalRegisterCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h } where
  index := ⟨3, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- The target-RAM consumer is selected from the original physical inventory. -/
@[expose] def ramSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    { circuit := FinalRamCheck.circuit target, generation := FinalRamCheck.generation target, Assumptions := (FinalRamCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h } where
  index := ⟨4, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- The complete target membership inventory follows the two sparse validators. -/
@[expose] def membershipSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    ((FinalRegisterValue.membership target).component
      (FinalRegisterValue.membership_height_lt_uint64 target)) where
  index := ⟨5, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- The complete target interval table follows fixed register membership. -/
@[expose] def ramMembershipSlot : TableSlot (ensemble source target auxiliary channels names channelNames registered).tables
    ((InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").component
      (InitialMemoryLookup.membership_height_lt_uint64 target.memory "sp1.native.target_memory")) where
  index := ⟨6, by rw [tables_eq]; simp⟩
  component_eq := rfl

/-- Forget only the closed verifier; all tables, rows, data and public input remain literal. -/
@[expose] def receiptWitness (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    EnsembleWitness (base target auxiliary channels names channelNames registered) :=
  (FinalMemoryChangeBoundary.closed source target).project witness

/-- The authoritative ordered final inventory, decoded through its existing implementation. -/
@[expose] def records (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    List (MemoryMsg (ZMod p)) :=
  FinalMemoryEnsemble.records (FinalMemoryReceipts.original (receiptWitness witness))

/-- The receipt proof view uses the actual shared fixed-lookup environment. -/
theorem receiptWitness_data (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    (receiptWitness witness).data = witness.data :=
  (FinalMemoryChangeBoundary.closed source target).project_data witness

theorem ramFinalTable_eq (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    FinalMemoryReceipts.ramTable (receiptWitness witness) = ramFinalSlot.table witness := rfl

theorem registerFinalTable_eq (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    FinalMemoryReceipts.registerTable (receiptWitness witness) = registerFinalSlot.table witness := by
  simp only [FinalMemoryReceipts.registerTable, FinalMemoryReceipts.registerWitness,
    FinalReceiptEnsemble.project, FinalReceiptEnsemble.table, TableSlot.table,
    FinalReceiptEnsemble.slot, TableSlot.setSelf, EnsembleWitness.ofCanonicalTables, EnsembleWitness.withEnsemble, receiptWitness,
    List.getElem_set_ne (by decide : 1 ≠ 0), registerFinalSlot, ClosedVerifier.project]

private theorem head_tables (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    witness.tables.take 7 = [registerFinalSlot.table witness, ramFinalSlot.table witness,
      terminalSlot.table witness, registerSlot.table witness, ramSlot.table witness, membershipSlot.table witness, ramMembershipSlot.table witness] := by
  have length : 7 ≤ witness.tables.length := by
    rw [← witness.same_length, tables_eq]
    simp
  rw [List.take_succ_eq_append_getElem (by omega : 6 < witness.tables.length),
    List.take_succ_eq_append_getElem (by omega : 5 < witness.tables.length),
    List.take_succ_eq_append_getElem (by omega : 4 < witness.tables.length),
    List.take_succ_eq_append_getElem (by omega : 3 < witness.tables.length),
    List.take_succ_eq_append_getElem (by omega : 2 < witness.tables.length),
    List.take_succ_eq_append_getElem (by omega : 1 < witness.tables.length),
    List.take_succ_eq_append_getElem (by omega : 0 < witness.tables.length)]
  rfl

private theorem auxiliary_silent (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (channel : RawChannel (ZMod p))
    (silent : ∀ component ∈ auxiliary, channel ∉ component.circuit.channels) :
    (witness.tables.drop 7).flatMap (·.interactionsWith channel) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro table member
  have component := List.mem_map_of_mem (f := fun table : Table (ZMod p) => table.component) member
  rw [List.map_drop, witness.tables_map_component, tables_eq] at component
  exact table.interactionsWith_nil_of_channel_not_mem (silent table.component component)

/-- A boundary-private channel retains precisely the verifier and all seven registered tables. -/
theorem private_interactions (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (channel : RawChannel (ZMod p))
    (silent : ∀ component ∈ auxiliary, channel ∉ component.circuit.channels) :
    witness.interactionsWith channel = witness.verifierInteractionsWith channel ++
      (registerFinalSlot.table witness).interactionsWith channel ++
      (ramFinalSlot.table witness).interactionsWith channel ++
      (terminalSlot.table witness).interactionsWith channel ++
      (registerSlot.table witness).interactionsWith channel ++
      (ramSlot.table witness).interactionsWith channel ++
      (membershipSlot.table witness).interactionsWith channel ++
      (ramMembershipSlot.table witness).interactionsWith channel := by
  simp only [EnsembleWitness.interactionsWith, EnsembleWitness.toTables,
    Tables.interactionsWith]
  rw [← List.take_append_drop 7 witness.tables, List.flatMap_append,
    auxiliary_silent witness channel silent, List.append_nil, head_tables]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Raw acceptance retains all original finalizer/check constraints when the closed demand
is forgotten. This does not project balance on the newly installed change channel. -/
theorem receiptWitness_constraints
    (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (checked : witness.Constraints) : (receiptWitness witness).Constraints :=
  (FinalMemoryChangeBoundary.closed source target).project_constraints witness |>.mp checked

/-- Static resource obligations; none depends on a witness or a semantic execution. -/
structure Interface (target : MemorySnapshot) (auxiliary : List (Component (ZMod p))) : Prop where
  /-- Target membership is supplied only by the installed fixed provider. -/
  membership : ∀ channel ∈ membershipChannels (p := p) target, ∀ component ∈ auxiliary,
    channel ∉ component.circuit.channels
  /-- Byte providers establish their own requirements from local constraints. -/
  byte : ∀ component ∈ auxiliary, ∀ env, component.operations.ConstraintsHold env →
    component.operations.ChannelRequirements byteChannel.toRaw env
  /-- Only the installed finalizers and validators may use the two complete-record channels. -/
  receipts : ∀ ram, ∀ component ∈ auxiliary,
    (FinalMemoryValue.channel ram).toRaw ∉ component.circuit.channels
  /-- Only the installed validators and verifier may use changed-location receipts. -/
  changes : ∀ component ∈ auxiliary,
    FinalMemoryChange.channel.toRaw ∉ component.circuit.channels

/-- Extending the physical resources cannot omit their channels from acceptance. -/
theorem auxiliary_channel_registered (component : Component (ZMod p))
    (member : component ∈ auxiliary) (channel : RawChannel (ZMod p))
    (used : channel ∈ component.circuit.channels) :
    channel ∈ (ensemble source target auxiliary channels names channelNames registered).channels := by
  exact List.mem_append_left _ (registered component member used)

private theorem byte_requirements (interface : Interface target auxiliary)
    (component : Component (ZMod p))
    (member : component ∈ (ensemble source target auxiliary channels names channelNames registered).tables)
    (env : Environment (ZMod p)) (checked : component.operations.ConstraintsHold env) :
    component.operations.ChannelRequirements byteChannel.toRaw env := by
  let nativeTables : List (Component (ZMod p)) :=
    [{ circuit := FinalMemoryReceipt.circuit false OrderedFinalProvider.registerCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRegisterProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.registerCircuit.Assumptions },
     { circuit := FinalMemoryReceipt.circuit true OrderedFinalProvider.ramCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRamProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.ramCircuit.Assumptions },
     (FinalMemoryEnsemble.viewFor .terminal).component,
     { circuit := FinalRegisterCheck.circuit target, generation := FinalRegisterCheck.generation target, Assumptions := (FinalRegisterCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }, { circuit := FinalRamCheck.circuit target, generation := FinalRamCheck.generation target, Assumptions := (FinalRamCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h },
     (FinalRegisterValue.membership target).component
      (FinalRegisterValue.membership_height_lt_uint64 target), (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").component
      (InitialMemoryLookup.membership_height_lt_uint64 target.memory "sp1.native.target_memory")]
  have split : component ∈ nativeTables ∨ component ∈ auxiliary := by
    simpa only [tables_eq, List.mem_append] using member
  rcases split with native | resource
  · apply Operations.requirements_of_not_mem _ _ _
      (component.inChannelsOrRequirements_of_constraints env checked)
    have silent : nativeTables.all (fun component =>
        !(component.circuit.channelsWithRequirements.map RawChannel.name).contains "SP1Byte") = true := rfl
    have valid := List.all_eq_true.mp silent component native
    intro used
    have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
    change (component.circuit.channelsWithRequirements.map RawChannel.name).contains "SP1Byte" = true at present
    rw [present] at valid
    contradiction
  · exact interface.byte component resource env checked

/-- Close Byte from its actual channel without assuming other ledgers are balanced. -/
theorem byte_guarantees_of_balancedChannel (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (interface : Interface target auxiliary) (checked : witness.Constraints)
    (balanced : witness.BalancedChannel byteChannel.toRaw) :
    ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw := by
  apply (witness.channelGuarantees_of_component_requirements byteChannel.toRaw checked
    balanced ?_ (byte_requirements interface)).2
  intro data
  apply Ensemble.verifierChannelRequirements_of_not_mem
  have noAssertions : (FinalMemoryChangeBoundary.closed (p := p) source target).operations.constraints = [] :=
    FinalMemoryChangeBoundary.raw_constraints _ _
  change byteChannel.toRaw ∉
    ((OrderedBoundaryVerifier.verifierProgram (PublicIO := unit) OrderedFinalProvider.channelName
      OrderedMemoryEnsemble.startKey OrderedMemoryEnsemble.endKey).andThen
      ((FinalMemoryChangeBoundary.closed source target).program
        (base target auxiliary channels names channelNames registered))).channelsWithRequirements
  simp only [Verifier.Program.channelsWithRequirements, Verifier.Program.operations,
    Verifier.Program.andThen, Verifier.operations_bind, ClosedVerifier.program,
    noAssertions, Verifier.checkZeros_operations, List.flatMap_nil, List.append_nil]
  simp [ClosedVerifier.emit, ClosedVerifier.operations, FinalMemoryChangeBoundary.closed,
    FinalMemoryChangeBoundary.circuit, FinalMemoryChangeBoundary.raw_interactions,
    OrderedBoundaryVerifier.verifierProgram, OrderedBoundaryVerifier.main, Verifier.ofInteractions,
    OrderedBoundary.channel, OrderedFinalProvider.channelName, FinalMemoryChange.channel, byteChannel, circuit_norm]

/-- Target reads stay inside the actual Byte ledger. Its own constraints and balance supply
their guarantees, together with those of the finalizers and every auxiliary table. -/
theorem byte_guarantees (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (interface : Interface target auxiliary) (checked : witness.Constraints)
    (balanced : witness.BalancedChannels) :
    ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw := by
  apply byte_guarantees_of_balancedChannel witness interface checked (balanced _ ?_)
  simp [ensemble, ClosedVerifier.install, base, FinalMemoryReceipts.ensemble,
    FinalMemoryReceipts.withRegisters, FinalReceiptEnsemble.install, Ensemble.replaceComponent,
    FinalMemoryEnsemble.ensemble,
    OrderedMemoryEnsemble.Inventory.ensemble, OrderedBoundaryEnsemble.ensemble, registry]

/-- Decode every physical register-check input, including inactive padding rows. -/
@[expose] def registerPhysicalInputs (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    List (FinalRegisterCheck.RowInput (ZMod p)) :=
  (registerSlot.table witness).table.map fun row =>
    valueFromOffset FinalRegisterCheck.RowInput 0
      (Environment.fromArray row witness.data)

/-- Semantic register inputs select active rows without changing the physical table or its ledger. -/
@[expose] def registerInputs (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    List (FinalRegisterCheck.Inputs (ZMod p)) :=
  ((registerPhysicalInputs witness).filter fun input => decide (input.2 = 1)).map Prod.fst

/-- Raw assertions constrain every physical register-check activity, before channel authentication. -/
theorem registerPhysicalInputs_binary (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (checked : witness.Constraints) :
    ∀ input ∈ registerPhysicalInputs witness, input.2 = 0 ∨ input.2 = 1 := by
  intro input member
  obtain ⟨row, present, rfl⟩ := List.mem_map.mp member
  have valid := (registerSlot.table_constraints witness checked) row present
  rw [registerSlot.table_component witness, Component.constraintsHold_iff] at valid
  simp only [Table.environment, witness.same_data (registerSlot.table witness) (registerSlot.table_mem witness)] at valid
  have binary := Guarded.activity_of_constraints (FinalRegisterCheck.activeCircuit target)
    (FinalRegisterCheck.guardSupported target) (varFromOffset FinalRegisterCheck.RowInput 0)
    (size FinalRegisterCheck.RowInput) (Environment.fromArray row witness.data) valid
  simpa only [Component.rowInput, Guarded.eval_activity, eval_varFromOffset_valueFromOffset, IsBool] using binary

/-- Decode every physical ram-check input, including inactive padding rows. -/
@[expose] def ramPhysicalInputs (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    List (FinalRamCheck.RowInput (ZMod p)) :=
  (ramSlot.table witness).table.map fun row =>
    valueFromOffset FinalRamCheck.RowInput 0
      (Environment.fromArray row witness.data)

/-- Semantic ram inputs select active rows without changing the physical table or its ledger. -/
@[expose] def ramInputs (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered)) :
    List (FinalRamCheck.Inputs (ZMod p)) :=
  ((ramPhysicalInputs witness).filter fun input => decide (input.2 = 1)).map Prod.fst

/-- Raw assertions constrain every physical ram-check activity, before channel authentication. -/
theorem ramPhysicalInputs_binary (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (checked : witness.Constraints) :
    ∀ input ∈ ramPhysicalInputs witness, input.2 = 0 ∨ input.2 = 1 := by
  intro input member
  obtain ⟨row, present, rfl⟩ := List.mem_map.mp member
  have valid := (ramSlot.table_constraints witness checked) row present
  rw [ramSlot.table_component witness, Component.constraintsHold_iff] at valid
  simp only [Table.environment, witness.same_data (ramSlot.table witness) (ramSlot.table_mem witness)] at valid
  have binary := Guarded.activity_of_constraints (FinalRamCheck.activeCircuit target)
    (FinalRamCheck.guardSupported target) (varFromOffset FinalRamCheck.RowInput 0)
    (size FinalRamCheck.RowInput) (Environment.fromArray row witness.data) valid
  simpa only [Component.rowInput, Guarded.eval_activity, eval_varFromOffset_valueFromOffset, IsBool] using binary

private theorem register_final_requirements :
    (FinalMemoryReceipt.circuit (p := p) false OrderedFinalProvider.registerCircuit).channelsWithRequirements =
      [memoryChannel.toRaw, (OrderedBoundary.channel OrderedFinalProvider.channelName).toRaw,
        (FinalMemoryValue.channel false).toRaw] := rfl

private theorem ram_final_requirements :
    (FinalMemoryReceipt.circuit (p := p) true OrderedFinalProvider.ramCircuit).channelsWithRequirements =
      [memoryChannel.toRaw, (OrderedBoundary.channel OrderedFinalProvider.channelName).toRaw,
        (FinalMemoryValue.channel true).toRaw] := rfl

/-- Close target membership from the installed fixed rows and this actual channel balance. -/
theorem membership_guarantees (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (interface : Interface target auxiliary) (checked : witness.Constraints)
    (channel : RawChannel (ZMod p)) (known : channel ∈ membershipChannels target)
    (balanced : witness.BalancedChannel channel) :
    ∀ table ∈ witness.tables,
      table.ChannelGuarantees channel := by
  let : channel.Consistent := by
    rcases List.mem_cons.mp known with rfl | known
    · infer_instance
    · obtain rfl := List.mem_singleton.mp known
      infer_instance
  apply (witness.channelGuarantees_of_requirements _ balanced ?_ ?_).2
  · apply Ensemble.verifierChannelRequirements_of_not_mem
    have noAssertions : (FinalMemoryChangeBoundary.closed (p := p) source target).operations.constraints = [] :=
      FinalMemoryChangeBoundary.raw_constraints _ _
    change channel ∉
      ((OrderedBoundaryVerifier.verifierProgram (PublicIO := unit) OrderedFinalProvider.channelName
        OrderedMemoryEnsemble.startKey OrderedMemoryEnsemble.endKey).andThen
        ((FinalMemoryChangeBoundary.closed source target).program
          (base target auxiliary channels names channelNames registered))).channelsWithRequirements
    simp only [Verifier.Program.channelsWithRequirements, Verifier.Program.operations,
      Verifier.Program.andThen, Verifier.operations_bind, ClosedVerifier.program,
      noAssertions, Verifier.checkZeros_operations, List.flatMap_nil, List.append_nil]
    simp only [membershipChannels, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl
    all_goals simp [ClosedVerifier.emit, ClosedVerifier.operations, FinalMemoryChangeBoundary.closed,
      FinalMemoryChangeBoundary.circuit, FinalMemoryChangeBoundary.raw_interactions,
      OrderedBoundaryVerifier.verifierProgram, OrderedBoundaryVerifier.main, Verifier.ofInteractions,
      OrderedBoundary.channel, OrderedFinalProvider.channelName, FinalMemoryChange.channel,
      FinalRegisterValue.membership, InitialMemoryLookup.membership, StaticTable.channel, circuit_norm]
  · intro table member
    let consumers : List (Component (ZMod p)) :=
      [{ circuit := FinalMemoryReceipt.circuit false OrderedFinalProvider.registerCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRegisterProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.registerCircuit.Assumptions },
       { circuit := FinalMemoryReceipt.circuit true OrderedFinalProvider.ramCircuit, generation := (OrderedMemoryProvider.generation OrderedFinalProvider.channelName (FinalRamProvider.circuit (p := p)).name), Assumptions := OrderedFinalProvider.ramCircuit.Assumptions },
       (FinalMemoryEnsemble.viewFor .terminal).component,
       { circuit := FinalRegisterCheck.circuit target, generation := FinalRegisterCheck.generation target, Assumptions := (FinalRegisterCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }, { circuit := FinalRamCheck.circuit target, generation := FinalRamCheck.generation target, Assumptions := (FinalRamCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }]
    have location : table.component ∈ consumers ∨
        table.component ∈ [(FinalRegisterValue.membership target).component
      (FinalRegisterValue.membership_height_lt_uint64 target), (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").component
      (InitialMemoryLookup.membership_height_lt_uint64 target.memory "sp1.native.target_memory")] ∨
        table.component ∈ auxiliary := by
      have included := EnsembleWitness.component_mem_tables_of_mem member
      simpa only [tables_eq, consumers, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc] using included
    rcases location with consumer | fixed | resource
    · intro row rowMember
      apply Operations.requirements_of_not_mem _ _ _
        (table.component.inChannelsOrRequirements_of_constraints _ (checked table member row rowMember))
      simp only [membershipChannels, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl
      all_goals
        simp only [consumers, List.mem_cons, List.not_mem_nil, or_false] at consumer
        rcases consumer with same | same | same | same | same
        all_goals rw [same]
        all_goals simp [register_final_requirements, ram_final_requirements, FinalMemoryEnsemble.viewFor, OrderedMemoryEnsemble.terminalView,
          OrderedBoundaryEnd.circuit, FinalRegisterCheck.circuit, FinalRegisterCheck.activeCircuit, FinalRamCheck.circuit, FinalRamCheck.activeCircuit,
          StaticTable.channel, FinalRegisterValue.membership, InitialMemoryLookup.membership,
          FinalMemoryValue.channel, FinalMemoryChange.channel, OrderedBoundary.channel,
          OrderedFinalProvider.channelName, memoryChannel, circuit_norm]
    · have assumptions : table.Assumptions := by
        intro row _
        rcases List.mem_cons.mp fixed with fixed | fixed
        · rw [fixed]; trivial
        · rw [List.mem_singleton.mp fixed]; trivial
      intro row rowMember interaction emitted _
      exact (table.component.weakSoundness_of_no_guarantees (by
          rcases List.mem_cons.mp fixed with fixed | fixed
          · rw [fixed]; rfl
          · rw [List.mem_singleton.mp fixed]; rfl)
        (table.circuitAssumptions_of_assumptions assumptions row rowMember)
        (checked table member row rowMember)).2 interaction emitted
    · intro row rowMember
      apply Operations.requirements_of_not_mem _ _ _
        (table.component.inChannelsOrRequirements_of_constraints _ (checked table member row rowMember))
      exact fun used => interface.membership channel known _ resource
        (List.mem_append_right _ used)

private theorem check_spec (component : Component (ZMod p)) (member : component ∈
      [{ circuit := FinalRegisterCheck.circuit target, generation := FinalRegisterCheck.generation target, Assumptions := (FinalRegisterCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }, { circuit := FinalRamCheck.circuit target, generation := FinalRamCheck.generation target, Assumptions := (FinalRamCheck.circuit target).Assumptions, circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }])
    (env : Environment (ZMod p)) (checked : component.operations.ConstraintsHold env)
    (bytes : component.operations.ChannelGuarantees byteChannel.toRaw env)
    (membership : ∀ channel ∈ membershipChannels target,
      component.operations.ChannelGuarantees channel env) :
    component.Spec env := by
  have assumptions : component.CircuitAssumptions env := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> intro _ <;> trivial
  have used : component.circuit.channelsWithGuarantees ⊆
      [byteChannel.toRaw, (FinalMemoryValue.channel false).toRaw,
        (FinalMemoryValue.channel true).toRaw, FinalMemoryChange.channel.toRaw,
        (FinalRegisterValue.membership target).channel.toRaw, (InitialMemoryLookup.membership target.memory (2 ^ 48) "sp1.native.target_memory").channel.toRaw] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp only [FinalRegisterCheck.circuit, FinalRegisterCheck.activeCircuit, FinalRegisterValue.circuit, circuit_norm]
    · simp only [FinalRamCheck.circuit, FinalRamCheck.activeCircuit, FinalRamValue.circuit, circuit_norm]
      simp only [List.subset_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatten, List.mem_ofFn]
      aesop
  apply (Component.weakSoundness assumptions checked ?_).1
  rw [Operations.guarantees_iff _ _ _ (component.inChannelsOrGuarantees env)]
  intro channel member
  rcases List.mem_cons.mp (used member) with rfl | member
  · exact bytes
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact Operations.channelGuarantees_of_trivial _ (by
        simp [FinalMemoryValue.channel, Channel.toRaw]) _ _
    · exact Operations.channelGuarantees_of_trivial _ (by
        simp [FinalMemoryValue.channel, Channel.toRaw]) _ _
    · exact Operations.channelGuarantees_of_trivial _ (by
        simp [FinalMemoryChange.channel, Channel.toRaw]) _ _
    · exact membership _ (List.mem_cons_self ..)
    · exact membership _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-- Registered target contracts inherit Byte guarantees from the complete enclosing assembly. -/
theorem registerInputs_spec_of_channels (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (checked : witness.Constraints)
    (byte : ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw)
    (membership : ∀ channel ∈ membershipChannels target, ∀ table ∈ witness.tables,
      table.ChannelGuarantees channel) :
    ∀ input ∈ registerInputs witness, FinalRegisterCheck.Spec target input := by
  intro input member
  obtain ⟨input, selected, rfl⟩ := List.mem_map.mp member
  have physical := (List.mem_filter.mp selected).1
  have active := of_decide_eq_true (List.mem_filter.mp selected).2
  obtain ⟨row, present, rfl⟩ := List.mem_map.mp physical
  have constraints := (registerSlot.table_constraints witness checked) row present
  have bytes := (registerSlot.table_channelGuarantees witness byteChannel.toRaw
    byte) row present
  have members channel known := (registerSlot.table_channelGuarantees witness channel
    (membership channel known)) row present
  simp only [registerSlot.table_component witness] at members
  rw [registerSlot.table_component witness] at constraints bytes
  have valid := check_spec (target := target) _ (by simp) _ constraints bytes members
  simp only [Table.environment, witness.same_data (registerSlot.table witness) (registerSlot.table_mem witness)] at valid
  exact valid.2 active

/-- Authenticate target RAM reads with inherited Byte guarantees, retaining their physical rows. -/
theorem ramInputs_spec_of_channels (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (checked : witness.Constraints)
    (byte : ∀ table ∈ witness.tables, table.ChannelGuarantees byteChannel.toRaw)
    (membership : ∀ channel ∈ membershipChannels target, ∀ table ∈ witness.tables,
      table.ChannelGuarantees channel) :
    ∀ input ∈ ramInputs witness, FinalRamCheck.Spec target input := by
  intro input member
  obtain ⟨input, selected, rfl⟩ := List.mem_map.mp member
  have physical := (List.mem_filter.mp selected).1
  have active := of_decide_eq_true (List.mem_filter.mp selected).2
  obtain ⟨row, present, rfl⟩ := List.mem_map.mp physical
  have constraints := (ramSlot.table_constraints witness checked) row present
  have bytes := (ramSlot.table_channelGuarantees witness byteChannel.toRaw
    byte) row present
  have members channel known := (ramSlot.table_channelGuarantees witness channel
    (membership channel known)) row present
  simp only [ramSlot.table_component witness] at members
  rw [ramSlot.table_component witness] at constraints bytes
  have valid := check_spec (target := target) _ (by simp) _ constraints bytes members
  simp only [Table.environment, witness.same_data (ramSlot.table witness) (ramSlot.table_mem witness)] at valid
  exact valid.2 active

/-- Raw constraints and the complete Byte closure prove all registered target-check contracts. -/
theorem registerInputs_spec (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (interface : Interface target auxiliary) (checked : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ input ∈ registerInputs witness, FinalRegisterCheck.Spec target input := by
  apply registerInputs_spec_of_channels witness checked (byte_guarantees witness interface checked balanced)
  intro channel known
  apply membership_guarantees witness interface checked channel known (balanced _ ?_)
  simp only [membershipChannels, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  all_goals
  simp [ensemble, ClosedVerifier.install, base, FinalMemoryReceipts.ensemble,
    FinalMemoryReceipts.withRegisters, FinalReceiptEnsemble.install, Ensemble.replaceComponent,
    FinalMemoryEnsemble.ensemble, OrderedMemoryEnsemble.Inventory.ensemble, OrderedBoundaryEnsemble.ensemble, registry]

/-- The RAM target read is authenticated by the actual assembly's Byte ledger. -/
theorem ramInputs_spec (witness : EnsembleWitness (ensemble source target auxiliary channels names channelNames registered))
    (interface : Interface target auxiliary) (checked : witness.Constraints) (balanced : witness.BalancedChannels) :
    ∀ input ∈ ramInputs witness, FinalRamCheck.Spec target input := by
  apply ramInputs_spec_of_channels witness checked (byte_guarantees witness interface checked balanced)
  intro channel known
  apply membership_guarantees witness interface checked channel known (balanced _ ?_)
  simp only [membershipChannels, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl
  all_goals simp [ensemble, ClosedVerifier.install, base,
    FinalMemoryReceipts.ensemble, FinalMemoryReceipts.withRegisters, FinalReceiptEnsemble.install,
    Ensemble.replaceComponent, FinalMemoryEnsemble.ensemble,
    OrderedMemoryEnsemble.Inventory.ensemble, OrderedBoundaryEnsemble.ensemble, registry]

end SP1Clean.Soundness.FinalMemoryChecks
