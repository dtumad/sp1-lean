module

meta import SP1Clean.Math.SP1Field
meta import ToClean.Air.EnsembleCheck
meta import ToClean.Air.PublicVerifier
public import ToClean.Air.EnsembleCheck
public import ToClean.Air.TableBuild
public import SP1Clean.Math.SP1Field
public import ToClean.Air.PublicVerifier
import Clean.Utils.Tactics

/-! # Regression checks for finite ensemble acceptance

The same physical witness is checked against the raw statement theorem. Mutations separate
fixed membership, public boundary balance, and occurrence counts; disabled interactions still
consume capacity. These computations use the test library's existing compiler trust boundary.
-/

public section

open Clean hiding Table

namespace SP1CleanTest.Core.EnsembleCheck

open Air.Flat Circuit

@[expose] def values : Channel SP1Clean.SP1Field field where
  name := "values"
  Guarantees _ _ := True

@[expose] def allowed : StaticTable SP1Clean.SP1Field field where
  name := "allowed"
  length := 2
  row index := if index.val = 0 then 7 else 9
  index value := if value = 7 then 0 else 1
  Spec value := value = 7 ∨ value = 9
  contains_iff := by
    intro value
    constructor
    · rintro ⟨index, rfl⟩
      split <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

@[expose] def provider : GeneralFormalCircuit SP1Clean.SP1Field field unit where
  main value := do
    lookup allowed.toTable value
    values.push value
  Spec value _ _ := value = 7 ∨ value = 9
  ProverAssumptions value _ _ := value = 7 ∨ value = 9
  channelsWithRequirements := [values.toRaw]
  soundness := by
    circuit_proof_start [allowed, values]
    simp_all
  completeness := by
    circuit_proof_start [allowed, values]
    simp_all

@[expose] def verifier : Verifier.Program SP1Clean.SP1Field field where
  main value := Verifier.pull values value
  Spec _ _ := True
  soundness := by intro _ _; trivial

private def generation : WitnessGeneration.Generation SP1Clean.SP1Field field := .demand {
  channel := values
  trigger := .pull
  input value := pure (.witness (.expr value))
}

def ensemble : Ensemble SP1Clean.SP1Field field where
  tables := [{ circuit := provider, generation, Assumptions := (provider).Assumptions }]
  unique_names := by simp
  channels := [values.toRaw]
  unique_channel_names := by simp
  tables_channels := by
    intro table member
    obtain rfl := List.mem_singleton.mp member
    change [] ++ [values.toRaw] ⊆ _
    simp
  verifier := verifier
  verifier_channels := by
    intro channel member
    rw [Verifier.Program.mem_channels_iff, Operations.channels] at member
    simpa [verifier, circuit_norm] using member

/-- Finite meanings for the physical lookup and both sides of the public channel. -/
@[expose] def description : Air.Flat.EnsembleCheck ensemble where
  lookups := [FiniteLookup.ofStatic allowed]
  lookups_unique := by simp
  lookups_complete := by
    simp [ensemble, Component.lookups_eq, Component.rowOperations, provider, circuit_norm]
    rfl
/-- Static lookups need no prover-supplied data. -/
@[expose] def data (rows : List SP1Clean.SP1Field) : ProverData SP1Clean.SP1Field :=
  { publicInput := #[], tables := fun _ arity => (rows.map fun value => Vector.replicate arity value).toArray }

/-- Physical provider rows with the exact public input retained in the verifier. -/
def witness (publicInput : SP1Clean.SP1Field) (rows : List SP1Clean.SP1Field)
    (bounded : rows.length ≤ UInt64.size := by decide) : EnsembleWitness ensemble :=
  EnsembleWitness.ofTables ensemble
    [Table.build { circuit := provider, generation, Assumptions := (provider).Assumptions } rows (data rows) (ProverHint.empty SP1Clean.SP1Field) bounded (by trivial) rfl] publicInput rfl

/-- Both allowed values accept; malformed membership and boundary inventories reject. -/
@[expose] def outcomes : List (String × Bool × Bool) :=
  [("allowed-seven", true, description.checkWitness (witness 7 [7])),
   ("allowed-nine", true, description.checkWitness (witness 9 [9])),
   ("forbidden-eight", false, description.checkWitness (witness 8 [8])),
   ("missing-provider", false, description.checkWitness (witness 7 [])),
   ("duplicate-provider", false, description.checkWitness (witness 7 [7, 7])),
   ("wrong-public-input", false, description.checkWitness (witness 9 [7]))]

/-- Every named outcome comes from checking the physical witness. -/
theorem outcomes_correct : outcomes.all (fun outcome => outcome.2.1 == outcome.2.2) = true := by
  native_decide

/-- The computed positive case proves the actual raw Clean statement. -/
theorem accepted_statement : ensemble.Statement Balance.logUp 7 (witness 7 [7]).heights :=
  description.statement_of_checkWitness (witness 7 [7]) (by native_decide)

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A field-small channel used only to expose the strict occurrence limit. -/
@[expose] def tinyChannel : Channel (ZMod 3) field where
  name := "tiny"
  Guarantees _ _ := True

/-- Disabled interactions still occupy a position in the physical ledger. -/
@[expose] def disabled : Interaction (ZMod 3) :=
  ⟨tinyChannel.toRaw, .push, 0, #[0], rfl⟩

/-- Disabled occurrences below the characteristic are admissible. -/
theorem below_capacity : checkInteractionBalance 3 [disabled, disabled] = true := by native_decide

/-- Multiplicity zero does not bypass the strict characteristic limit. -/
theorem at_capacity : checkInteractionBalance 3 [disabled, disabled, disabled] = false := by native_decide

/-- Equal messages cancel in the field. Distinct payloads or channels cannot cancel. -/
example :
    let a := { disabled with mult := 2 }
    let b := { disabled with mult := 1 }
    let other := { tinyChannel with name := "other" }
    let cross := { b with channel := other.toRaw }
    let key := { b with msg := #[1] }
    let check := fun xs => EnsembleCheck.checkChannel (ChannelTotals.index xs) tinyChannel.toRaw
      (fun _ => true) (fun _ => 0)
    check [a,b] = true ∧ check [a,cross] = false ∧ check [a,key] = false ∧
      check [b,{ b with direction := .pull }] = true ∧ check [] = true := by
  native_decide

/-- Native balance uses its complete physical list even if the fallback gives a different count.
Delegating the balance uses the supplied count with the same strict field limit. -/
theorem selected_capacity :
    let check := Air.Flat.EnsembleCheck.checkChannel (Air.Flat.ChannelTotals.index (List.replicate 3 disabled)) tinyChannel.toRaw
    check (fun _ => true) (fun _ => 0) = false ∧
      check (fun _ => false) (fun _ => 3) = false ∧ check (fun _ => false) (fun _ => 2) = true := by
  native_decide

/-- The raw LogUp contract includes capacity even when every count is zero. -/
theorem disabled_capacity_is_raw :
    ¬ (([disabled, disabled, disabled].length < 3) ∧ LogUpBalanced [disabled, disabled, disabled]) := by
  rw [← checkInteractionBalance_iff 3]
  exact Bool.false_ne_true ∘ (at_capacity.symm.trans ·)

/-- The public assertion keeps its original semantic proof boundary. -/
@[expose] def assertedVerifier : GeneralFormalCircuit SP1Clean.SP1Field field unit where
  main value := assertZero (value - 7)
  Spec value _ _ := value = 7
  ProverAssumptions value _ _ := value = 7
  soundness := by
    circuit_proof_start
    exact sub_eq_zero.mp h_holds
  completeness := by
    circuit_proof_start
    simp_all

/-- The existing semantic assertion is installed through ordinary verifier interactions. -/
@[expose] def publicCheck : PublicVerifier SP1Clean.SP1Field field where
  name := "boundary"
  circuit := assertedVerifier
  assumptions := by intros; trivial
  length_zero := by intro value; rfl
  lookups := by intros; rfl
  interactions := by intros; rfl

/-- Public checks need no physical prover table. -/
@[expose] def boundaryEnsemble : Ensemble SP1Clean.SP1Field field := publicCheck.install (.empty SP1Clean.SP1Field field)

/-- The generated check channel is the only channel in this table-free ensemble. -/
@[expose] def boundaryDescription : Air.Flat.EnsembleCheck boundaryEnsemble where
  lookups := []
  lookups_unique := by simp
  lookups_complete := by simp [boundaryEnsemble, PublicVerifier.install, Ensemble.empty]
/-- Public input is retained even with no prover tables. -/
@[expose] def boundaryWitness (value : SP1Clean.SP1Field) : EnsembleWitness boundaryEnsemble :=
  EnsembleWitness.ofTables boundaryEnsemble [] value rfl

/-- The satisfying public assertion accepts. -/
theorem verifier_accepts :
    boundaryDescription.checkWitness (boundaryWitness 7) = true := by native_decide

/-- An invalid public assertion rejects independently of any row or balance checks. -/
theorem verifier_rejects :
    boundaryDescription.checkWitness (boundaryWitness 9) = false := by native_decide

end SP1CleanTest.Core.EnsembleCheck
