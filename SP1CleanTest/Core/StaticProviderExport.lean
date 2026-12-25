module

meta import Clean.Air.WitnessGeneration.Validation
meta import SP1CleanTest.Core.ComponentExport
meta import ToClean.Air.EnsembleCheck
meta import ToClean.Air.StaticProvider
meta import ToClean.Circuit.StaticTable
public import SP1CleanTest.Core.ComponentExport
public import SP1Clean.Math.SP1Field
public import ToClean.Air.StaticProvider
public import ToClean.Air.EnsembleCheck
public import ToClean.Circuit.StaticTable

/-! # Built-in export of empty, padded and duplicate membership tables

Use the production ToClean provider and Clean's scheduler directly. Independent raw checks retain
every original row and every inactive occurrence. Rust supplies separate fixed-row expectations
and backend mutations; these fixtures do not assert scheduler completeness or a lowering proof.
-/

public section

open Clean

namespace SP1CleanTest.Core.StaticProviderExport

open Air.Flat Circuit

abbrev Requests := ProvableVector field 2

/-- Small named inventories cover empty tables, padding, duplicates and genuine zero values. -/
structure Fixture where
  name : String
  rows : List SP1Clean.SP1Field
  bounded : rows.length ≤ 5

@[expose] def table (fixture : Fixture) : StaticTable SP1Clean.SP1Field field :=
  StaticTable.ofRows "fixture.membership" fixture.rows

private theorem height_bounded (fixture : Fixture) : (table fixture).height < UInt64.size := by
  have padded := (table fixture).height_lt_double
  have bounded := fixture.bounded
  change (table fixture).height < 2 * max fixture.rows.length 1 at padded
  norm_num [UInt64.size] at *
  omega

@[expose] def verifier (fixture : Fixture) : Verifier.Program SP1Clean.SP1Field Requests where
  Spec _ _ := True
  soundness := by intros; trivial
  main requests := do
    Verifier.pull (table fixture).channel ⟨requests[0], 1⟩
    Verifier.pull (table fixture).channel ⟨requests[1], 1⟩

@[expose] def ensemble (fixture : Fixture) : Ensemble SP1Clean.SP1Field Requests where
  tables := [(table fixture).component (by exact height_bounded fixture)]
  unique_names := by simp
  channels := [(table fixture).channel.toRaw]
  verifier := verifier fixture
  unique_channel_names := by simp
  tables_channels := by
    intro component member
    obtain rfl := List.mem_singleton.mp member
    change [(table fixture).channel.toRaw] ⊆ _
    simp
  verifier_channels := by
    intro channel member
    simp [Verifier.Program.channels, Verifier.Program.channelsWithGuarantees,
      Verifier.Program.channelsWithRequirements, Verifier.Program.operations, verifier,
      circuit_norm] at member
    simpa using member

@[expose] def emptyEnsemble (fixture : Fixture) : Ensemble SP1Clean.SP1Field unit where
  tables := [(table fixture).component (by exact height_bounded fixture)]
  unique_names := by simp
  channels := [(table fixture).channel.toRaw]
  unique_channel_names := by simp
  tables_channels := by
    intro component member
    obtain rfl := List.mem_singleton.mp member
    change [(table fixture).channel.toRaw] ⊆ _
    simp
  verifier_channels := by simp [Verifier.Program.channels, circuit_norm]

@[expose] def description (fixture : Fixture) : Air.Flat.EnsembleCheck (ensemble fixture) where
  lookups := []
  lookups_unique := by simp
  lookups_complete := by
    simp [ensemble, Component.lookups_eq, Component.rowOperations,
      StaticTable.component, StaticTable.provider, circuit_norm]

@[expose] def emptyDescription (fixture : Fixture) : Air.Flat.EnsembleCheck (emptyEnsemble fixture) where
  lookups := []
  lookups_unique := by simp
  lookups_complete := by
    simp [emptyEnsemble, Component.lookups_eq, Component.rowOperations,
      StaticTable.component, StaticTable.provider, circuit_norm]

@[expose] def generate (fixture : Fixture) (requests : Requests SP1Clean.SP1Field) :
    Except String (EnsembleWitness (ensemble fixture)) :=
  WitnessGeneration.generate (ensemble fixture) 8 requests () |>.mapError toString

@[expose] def generateEmpty (fixture : Fixture) : Except String (EnsembleWitness (emptyEnsemble fixture)) :=
  WitnessGeneration.generate (emptyEnsemble fixture) 8 () () |>.mapError toString

/-- Include a real zero payload beside zero padding and repeated first/non-first payloads. -/
@[expose] def fixtures : List Fixture :=
  [⟨"empty", [], by decide⟩, ⟨"singleton", [0], by decide⟩, ⟨"uneven", [7, 0, 9], by decide⟩,
    ⟨"duplicates", [0, 7, 0, 7, 9], by decide⟩, ⟨"zeroes", [0, 0, 0, 0, 0], by decide⟩]

@[expose] def requests : List (Requests SP1Clean.SP1Field) :=
  ([0, 7, 9, 11] : List SP1Clean.SP1Field).flatMap fun a =>
    ([0, 7, 9, 11] : List SP1Clean.SP1Field).map fun b => #v[a, b]

@[expose] def rustExports : List (String × Except String String) := fixtures.flatMap fun fixture =>
  [(s!"static_{fixture.name}.rs", Backends.Plonky3.Print.ensembleToRust (ComponentExport.fixture (ensemble fixture)) 8),
   (s!"static_{fixture.name}_unused.rs", Backends.Plonky3.Print.ensembleToRust (ComponentExport.fixture (emptyEnsemble fixture)) 8)]

theorem cases_correct : fixtures.all (fun fixture => requests.all fun request =>
    (match generate fixture request with
    | .ok witness => (description fixture).checkWitness witness
    | .error _ => false) == (fixture.rows.contains request[0] && fixture.rows.contains request[1])) = true := by
  native_decide

theorem unused_correct : fixtures.all (fun fixture =>
    (generateEmpty fixture).map (fun witness =>
      (emptyDescription fixture).checkWitness witness &&
        witness.interactions.length == (table fixture).height &&
        witness.interactions.all (·.mult == 0)) == .ok true) = true := by native_decide

theorem exports_succeed : rustExports.all (fun entry => entry.2.isOk) = true := by native_decide

end SP1CleanTest.Core.StaticProviderExport
