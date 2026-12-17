module

public import SP1Clean.Native.Operations.OrderedBoundaryVerifier
public import SP1ToMathlib.RankedGrounding
public import ToClean.Air.TransitionView
import ToClean.Air.TableBuild

/-! # Ordered inventories from the actual Clean ensemble ledger

The verifier fixes both endpoints. Every row of a registered transition component contributes
its proved gated pair, including disabled occurrences; auxiliary components omit the private
control channel. Clean channel balance retains the full physical count bound and gives endpoint
balance of active rows. Local strict-order specifications then exclude duplicate keys and cycles.

This is the shared initialization/finalization inventory construction. Local specifications
are supplied by the enclosing ensemble's table-soundness phase; no provider uniqueness or
endpoint-permutation premise is accepted here.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.OrderedBoundaryEnsemble

open Circuit Air.Flat Multiset.RankedGrounding

variable {PublicIO : TypeMap} [ProvableType PublicIO]

variable {p : ℕ} [Fact p.Prime]

@[expose] def ensemble {PublicIO : TypeMap} [ProvableType PublicIO] (name : String) (initial final : Word (ZMod p))
    (views : List (TransitionView (OrderedBoundary.channel (p := p) name)))
    (auxiliary : List (Component (ZMod p))) (channels : List (RawChannel (ZMod p)))
    (names : ((views.map (·.component) ++ auxiliary).map (·.circuit.name)).Nodup)
    (channelNames : (((OrderedBoundary.channel name).toRaw :: channels).map (·.name)).Nodup := by assumption)
    (registered : ∀ table ∈ views.map (·.component) ++ auxiliary,
      table.circuit.channels ⊆ (OrderedBoundary.channel name).toRaw :: channels := by assumption) :
    Ensemble (ZMod p) PublicIO where
  tables := views.map (·.component) ++ auxiliary
  unique_names := names
  channels := (OrderedBoundary.channel name).toRaw :: channels
  verifier := OrderedBoundaryVerifier.verifierProgram name initial final
  unique_channel_names := channelNames
  tables_channels := registered
  verifier_channels := by
    intro selected member
    rw [Verifier.Program.mem_channels_iff] at member
    simp only [OrderedBoundaryVerifier.verifierProgram, Verifier.Program.circuitOperations,
      Verifier.Program.operations] at member
    rw [Operations.channels, Verifier.ofInteractions_interactions] at member
    simp only [OrderedBoundaryVerifier.main, circuit_norm] at member
    subst selected
    exact List.mem_cons_self ..

abbrev PhysicalRow (name : String) :=
  TransitionView (OrderedBoundary.channel (p := p) name) × Environment (ZMod p)

variable {name : String} {initial final : Word (ZMod p)}
variable {views : List (TransitionView (OrderedBoundary.channel (p := p) name))}
variable {auxiliary : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}

variable {names : ((views.map (·.component) ++ auxiliary).map (·.circuit.name)).Nodup}
variable {channelNames : (((OrderedBoundary.channel name).toRaw :: channels).map (·.name)).Nodup}
variable {registered : ∀ table ∈ views.map (·.component) ++ auxiliary,
  table.circuit.channels ⊆ (OrderedBoundary.channel name).toRaw :: channels}

abbrev Witness := EnsembleWitness (ensemble (PublicIO := PublicIO) name initial final views auxiliary channels names channelNames registered)

variable (witness : Witness (PublicIO := PublicIO) (name := name) (initial := initial) (final := final)
  (views := views) (auxiliary := auxiliary) (channels := channels) (names := names)
  (channelNames := channelNames) (registered := registered))

/-- Every physical row, including disabled padding and its original data context. -/
@[expose] def physicalRows :=
  TransitionView.readRows views (witness.tables.take views.length)

/-- Active semantic transitions selected from the complete physical inventory. -/
@[expose] def rows :=
  TransitionView.readActiveRows views (witness.tables.take views.length)

theorem tables_aligned :
    List.Forall₂ (fun view table => view.component = table.component)
      views (witness.tables.take views.length) := by
  apply TransitionView.aligned_of_map_eq
  have same := congrArg (List.take views.length) witness.tables_map_component
  simpa only [← List.map_take, ensemble, List.take_left', List.length_map] using same.symm

private theorem auxiliary_silent
    (privateChannel : ∀ component ∈ auxiliary,
      (OrderedBoundary.channel name).toRaw ∉ component.circuit.channels) :
    (witness.tables.drop views.length).flatMap
      (·.interactionsWith (OrderedBoundary.channel name).toRaw) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro table member
  have same := congrArg (List.drop views.length) witness.tables_map_component
  have componentMem : table.component ∈ auxiliary := by
    have : table.component ∈ (witness.tables.drop views.length).map (·.component) :=
      List.mem_map.mpr ⟨table, member, rfl⟩
    have mapped : (witness.tables.drop views.length).map (·.component) = auxiliary := by
      simpa only [← List.map_drop, ensemble, List.drop_left', List.length_map] using same
    rwa [mapped] at this
  rw [Table.interactionsWith_eq_filter]
  apply List.filter_eq_nil_iff.mpr
  intro interaction member equal
  have equal' : interaction.channel = (OrderedBoundary.channel name).toRaw := by simpa using equal
  exact privateChannel table.component componentMem
    (equal' ▸ table.channel_mem_channels_of_mem_interactions interaction member)

/-- This equality is derived from physical tables and circuit interfaces, not a shadow ledger. -/
theorem interactions_eq
    (privateChannel : ∀ component ∈ auxiliary,
      (OrderedBoundary.channel name).toRaw ∉ component.circuit.channels) :
    witness.interactionsWith (OrderedBoundary.channel name).toRaw =
      (OrderedBoundary.channel name).gatedTransitionLedger initial final (physicalRows witness)
        (fun row => row.2 row.1.activity) (fun row => row.1.edge row.2) := by
  have verifier : witness.verifierInteractionsWith (OrderedBoundary.channel name).toRaw =
      [(OrderedBoundary.channel name).pushedValue initial,
       (OrderedBoundary.channel name).pulledValue final] := by
    simp only [EnsembleWitness.verifierInteractionsWith, Ensemble.verifierOperations, ensemble,
      Verifier.Program.circuitOperations, Verifier.Program.operations,
      OrderedBoundaryVerifier.verifierProgram]
    rw [Verifier.ofInteractions_values, OrderedBoundaryVerifier.interactionValues]
  simp only [EnsembleWitness.interactionsWith, verifier, EnsembleWitness.toTables,
    Tables.interactionsWith]
  have split := List.take_append_drop views.length witness.tables
  rw [← split, List.flatMap_append, auxiliary_silent witness privateChannel, List.append_nil]
  rw [TransitionView.readRows_interactions views _ (tables_aligned witness)]
  rfl

/-- The control-channel count guard and endpoint permutation follow from actual AIR balance. -/
theorem endpointBalanced
    (privateChannel : ∀ component ∈ auxiliary,
      (OrderedBoundary.channel name).toRaw ∉ component.circuit.channels)
    (valid : ∀ table ∈ witness.tables.take views.length, table.Spec)
    (balanced : BalancedInteractions (witness.interactionsWith (OrderedBoundary.channel name).toRaw)) :
    EndpointBalanced (↑(rows witness) : Multiset (PhysicalRow (p := p) name))
      (fun row => row.1.edge row.2) initial final := by
  classical
  rw [interactions_eq witness privateChannel] at balanced
  have binary := TransitionView.readRows_activity_binary views _ (tables_aligned witness) valid
  have perm := ((OrderedBoundary.channel name).gatedTransitionLedger_balanced_iff
    initial final (physicalRows witness) (fun row => row.2 row.1.activity)
      (fun row => row.1.edge row.2) binary).mp balanced
  exact Quot.sound perm

/-- Every active boundary row occurs on one exhaustive strict trail. No caller supplies its
order, coverage, or distinctness. -/
theorem exhaustiveTrail
    (privateChannel : ∀ component ∈ auxiliary,
      (OrderedBoundary.channel name).toRaw ∉ component.circuit.channels)
    (valid : ∀ table ∈ witness.tables.take views.length, table.Spec)
    (balanced : BalancedInteractions (witness.interactionsWith (OrderedBoundary.channel name).toRaw))
    (strict : ∀ row ∈ rows witness, Word.toNat (row.1.edge row.2).1 < Word.toNat (row.1.edge row.2).2) :
    ExhaustiveTrail (↑(rows witness) : Multiset (PhysicalRow (p := p) name))
      (fun row => row.1.edge row.2) initial final := by
  classical
  exact exists_exhaustiveTrail_of_endpointBalanced _ _ Word.toNat initial final
    (endpointBalanced witness privateChannel valid balanced) strict

/-- The row environments used by the control ledger inherit their actual table specifications. -/
theorem rows_spec (valid : witness.Spec) :
    ∀ row ∈ rows witness, row.1.component.Spec row.2 := by
  intro row member
  exact TransitionView.readRows_spec views _ (tables_aligned witness)
    (fun table member => valid.2 table (List.mem_of_mem_take member)) row
    (TransitionView.mem_readActiveRows.mp member).1

/-- Lift a registry's local strict-order contracts to active transition rows. -/
theorem rows_strict
    (strict : ∀ view ∈ views, ∀ env, view.component.Spec env → env view.activity = 1 →
      Word.toNat (view.edge env).1 < Word.toNat (view.edge env).2)
    (valid : witness.Spec) : ∀ row ∈ rows witness,
      Word.toNat (row.1.edge row.2).1 < Word.toNat (row.1.edge row.2).2 := by
  intro row member
  have active := TransitionView.mem_readActiveRows.mp member
  exact strict row.1 (TransitionView.readRows_view_mem _ _ row active.1) row.2
    (rows_spec witness valid row member) active.2

/-- Only the inventory's own table specifications and private-channel balance are needed.
Auxiliary components may still be undergoing their separate execution-grounding proof. -/
theorem keys_nodup_of_tables
    (privateChannel : ∀ component ∈ auxiliary,
      (OrderedBoundary.channel name).toRaw ∉ component.circuit.channels)
    (strict : ∀ view ∈ views, ∀ env, view.component.Spec env → env view.activity = 1 →
      Word.toNat (view.edge env).1 < Word.toNat (view.edge env).2)
    (valid : ∀ table ∈ witness.tables.take views.length, table.Spec)
    (balanced : witness.BalancedChannel (OrderedBoundary.channel name).toRaw) :
    ((rows witness).map fun row => Word.toNat (row.1.edge row.2).2).Nodup := by
  classical
  exact rankedKeys_nodup_list (rows witness) (fun row => row.1.edge row.2) Word.toNat initial final
    (endpointBalanced witness privateChannel valid balanced) (by
      intro row member
      have active := TransitionView.mem_readActiveRows.mp member
      exact strict row.1 (TransitionView.readRows_view_mem _ _ row active.1) row.2
        (TransitionView.readRows_spec views _ (tables_aligned witness) valid row active.1) active.2)

/-- Strict local specifications and actual global balance force distinct destination ranks. -/
theorem keys_nodup_of_specs
    (privateChannel : ∀ component ∈ auxiliary,
      (OrderedBoundary.channel name).toRaw ∉ component.circuit.channels)
    (strict : ∀ view ∈ views, ∀ env, view.component.Spec env → env view.activity = 1 →
      Word.toNat (view.edge env).1 < Word.toNat (view.edge env).2)
    (valid : witness.Spec) (balanced : witness.BalancedChannels) :
    ((rows witness).map fun row => Word.toNat (row.1.edge row.2).2).Nodup :=
  keys_nodup_of_tables witness privateChannel strict
    (fun table member => valid.2 table (List.mem_of_mem_take member))
    (balanced _ (List.mem_cons_self ..))

end SP1Clean.Soundness.OrderedBoundaryEnsemble
