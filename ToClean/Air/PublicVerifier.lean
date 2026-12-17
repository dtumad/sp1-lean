module

public import ToClean.Air.VerifierChannel
public import ToClean.Circuit.VerifierAssertions
public import Clean.Circuit.Foundations

/-! # Public assertions in an interaction-only verifier

This adapter reuses the assertions and semantic specification of a proved zero-witness circuit.
It installs those assertions through Clean's ordinary verifier interactions: each checked value is
pulled on a dedicated channel and zero is pushed. Physical rows and their canonical derived data
are preserved. The new ledger retains two occurrences per assertion, including repeated zeros.

Installation derives a fresh channel name from the complete registered and actual interaction
inventory. Only Clean's occurrence bound remains a static composition obligation; an execution
caller supplies no extra freshness, readiness or validity hypothesis.
The adapter belongs upstream beside `Verifier.Program` and should disappear when Clean provides
an equivalent public-assertion interface.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat
open Circuit

variable {F : Type} [FiniteField F] {PublicIO : TypeMap} [ProvableType PublicIO]

/-- A proved public assertion circuit with no private cells, lookups or channel traffic. -/
structure PublicVerifier (F : Type) [FiniteField F] (PublicIO : TypeMap) [ProvableType PublicIO] where
  /-- Human-readable prefix for the automatically separated check-channel name. -/
  name : String
  /-- The semantic proof boundary supplying the actual public assertions. -/
  circuit : GeneralFormalCircuit F PublicIO unit
  /-- The checker requires no unverified soundness precondition. -/
  assumptions : ∀ input data, circuit.Assumptions input data
  /-- Public assertions allocate no private cells. -/
  length_zero : ∀ input, circuit.localLength input = 0
  /-- Every raw lookup obligation is absent. -/
  lookups : ∀ input offset, ((circuit.main input).operations offset).lookups = []
  /-- Channel traffic is supplied solely by the assertion adapter. -/
  interactions : ∀ input offset, ((circuit.main input).operations offset).interactions = []

namespace PublicVerifier
variable (check : PublicVerifier F PublicIO)

/-- The literal assertions of the existing proved circuit. -/
def assertions (input : Var PublicIO F) : List (Expression F) :=
  ((check.circuit.main input).operations (size PublicIO)).constraints

/-- Fresh name derived from the complete original interaction inventory. -/
abbrev channelName (ens : Ensemble F PublicIO) : String :=
  VerifierChannel.channelName check.name ens

/-- Dedicated channel enforcing the public assertions. -/
abbrev channel (ens : Ensemble F PublicIO) : RawChannel F :=
  VerifierChannel.channel check.name ens

/-- Raw acceptance of the original public assertion circuit. -/
def Checks (input : PublicIO F) (data : ProverData F) : Prop :=
  ((check.circuit.main (varFromOffset PublicIO 0)).operations (size PublicIO)).ConstraintsHold
    (Environment.fromInput input data)

/-- A public assertion has no private cells. Its bundled completeness proof therefore
establishes the literal checks in any public environment satisfying its prover assumptions. -/
theorem checks_of_proverAssumptions (input : PublicIO F) (data : ProverData F) (hint : ProverHint F)
    (assumptions : check.circuit.ProverAssumptions input data hint) : check.Checks input data := by
  let vars := varFromOffset (F := F) PublicIO 0
  let env : ProverEnvironment F := ⟨Environment.fromInput input data, hint⟩
  let ops := (check.circuit.main vars).operations (size PublicIO)
  have length : FlatOperation.localLength ops.toFlat = 0 :=
    FlatOperation.localLength_toFlat.trans ((check.circuit.localLength_eq vars _).trans (check.length_zero vars))
  have uses : env.UsesLocalWitnesses (size PublicIO) ops := by
    rw [ProverEnvironment.usesLocalWitnesses_iff_flat, ProverEnvironment.usesLocalWitnessesFlat_iff_extends]
    intro i
    exact (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt length)).elim
  apply (check.circuit.constraintsHold_of_usesLocalWitnesses (size PublicIO) env vars uses ?_).1
  rw [CircuitType.eval_var_prover_to_verifier]
  change check.circuit.ProverAssumptions (eval (Environment.fromInput input data) vars) data hint
  rwa [ProvableType.Clean.eval_fromInput_varFromOffset_zero]

/-- Exact count bound for the added pull/push pairs, including repeated zero checks. -/
def CountBound : Prop :=
  2 * (check.assertions (varFromOffset PublicIO 0)).length < ringChar F

/-- Clean's verifier program retains the circuit's semantic specification. -/
def program (ens : Ensemble F PublicIO) : Verifier.Program F PublicIO where
  main input := Verifier.checkZeros (check.channelName ens) (check.assertions input)
  Spec input data := check.circuit.Spec input () data
  soundness := by
    intro data guarantees
    let env := data.publicEnvironment
    have checked := (Verifier.checkZeros_guarantees (check.channelName ens)
      (check.assertions (varFromOffset PublicIO 0)) env).mp guarantees
    have constraints :
        ((check.circuit.main (varFromOffset PublicIO 0)).operations (size PublicIO)).ConstraintsHold env := by
      refine ⟨checked, ?_⟩
      simp [check.lookups]
    have silent :
        ((check.circuit.main (varFromOffset PublicIO 0)).operations (size PublicIO)).FullGuarantees env := by
      simp [Operations.FullGuarantees, check.interactions]
    exact (check.circuit.spec_of_constraintsHold (size PublicIO) env
      (varFromOffset PublicIO 0) (check.assumptions _ _) constraints silent).1

/-- Balance on the fresh channel enforces exactly the old raw assertions and the count bound. -/
theorem program_balanced_iff (ens : Ensemble F PublicIO) (input : PublicIO F) (data : ProverData F) :
    BalancedInteractions ((check.program ens).circuitOperations.interactionValuesWith (check.channel ens)
      (Environment.fromInput input data)) ↔ check.Checks input data := by
  change BalancedInteractions ((Verifier.checkZeros (check.channelName ens)
    (check.assertions (varFromOffset PublicIO 0))).circuitOperations.interactionValuesWith
      (Verifier.zeroChannel (check.channelName ens)).toRaw (Environment.fromInput input data)) ↔ _
  rw [Verifier.checkZeros_balanced_iff]
  simp [Checks, assertions, Operations.ConstraintsHold, check.lookups]

/-- Append checks using the existing verifier monad and retain the physical inventory. -/
def install (ens : Ensemble F PublicIO) : Ensemble F PublicIO :=
  { ens with
    channels := ens.channels ++ [check.channel ens]
    unique_channel_names := by
      rw [List.map_append, List.nodup_append]
      refine ⟨ens.unique_channel_names, by simp, ?_⟩
      intro a ha b hb same
      have hb' : b = (check.channel ens).name := by simpa using hb
      apply VerifierChannel.name_not_mem check.name ens
      rwa [same, hb'] at ha
    verifier := ens.verifier.andThen (check.program ens)
    tables_channels := fun table member _ used =>
      List.mem_append_left _ (ens.tables_channels table member used)
    verifier_channels := by
      intro channel member
      rcases (Verifier.Program.mem_andThen_channels ens.verifier (check.program ens) channel).mp member
        with old | added
      · exact List.mem_append_left _ (ens.verifier_channels old)
      · exact List.mem_append_right _ (Verifier.checkZeros_channels _ _ added) }

private theorem fresh (ens : Ensemble F PublicIO) : VerifierChannel.Fresh check.name ens :=
  VerifierChannel.fresh check.name ens

/-- Automatic installation never reuses a registered channel. -/
theorem channel_not_mem (ens : Ensemble F PublicIO) : check.channel ens ∉ ens.channels :=
  (check.fresh ens).unregistered

/-- Forget the additional public check, preserving the literal committed table list. -/
def project {ens : Ensemble F PublicIO} (witness : EnsembleWitness (check.install ens)) :
    EnsembleWitness ens :=
  witness.withEnsemble ens rfl

/-- Projection preserves public input. -/
@[simp] theorem project_publicInput {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    (check.project witness).publicInput = witness.publicInput := rfl

/-- Projection preserves canonical committed data because it preserves the physical rows. -/
@[simp] theorem project_data {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    (check.project witness).data = witness.data := rfl

/-- Projection preserves every physical table and row. -/
@[simp] theorem project_tables {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    (check.project witness).tables = witness.tables := rfl

/-- Use the same committed rows as a candidate for the strengthened verifier. -/
def lift {ens : Ensemble F PublicIO} (witness : EnsembleWitness ens) :
    EnsembleWitness (check.install ens) :=
  witness.withEnsemble (check.install ens) rfl

/-- Physical constraints are identical; the public checks are enforced through balance. -/
theorem project_constraints {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    witness.Constraints ↔ (check.project witness).Constraints := Iff.rfl

/-- Installing public assertions preserves the verifier's complete ledger on every other channel. -/
theorem install_verifier_interactions (ens : Ensemble F PublicIO) (env : Environment F)
    (selected : RawChannel F) (different : check.channel ens ≠ selected) :
    (check.install ens).verifierOperations.interactionValuesWith selected env =
      ens.verifierOperations.interactionValuesWith selected env := by
  change (ens.verifier.andThen (check.program ens)).circuitOperations.interactionValuesWith selected env = _
  rw [Verifier.Program.andThen_values]
  change _ ++ (Verifier.checkZeros (check.channelName ens)
    (check.assertions (varFromOffset PublicIO 0))).circuitOperations.interactionValuesWith selected env = _
  rw [Verifier.checkZeros_other_values _ _ _ _ different, List.append_nil]

/-- Public assertions leave every previously registered verifier channel unchanged. -/
theorem install_verifier_interactions_of_mem (ens : Ensemble F PublicIO) (env : Environment F)
    (selected : RawChannel F) (registered : selected ∈ ens.channels) :
    (check.install ens).verifierOperations.interactionValuesWith selected env =
      ens.verifierOperations.interactionValuesWith selected env := by
  apply check.install_verifier_interactions
  intro same
  exact check.channel_not_mem ens (same ▸ registered)

/-- Projection preserves the literal ledger of every other channel. -/
theorem project_interactions {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) (selected : RawChannel F)
    (different : check.channel ens ≠ selected) :
    (check.project witness).interactionsWith selected = witness.interactionsWith selected := by
  change _ = (check.install ens).verifierOperations.interactionValuesWith
    selected (Environment.fromInput witness.publicInput witness.data) ++ _
  rw [check.install_verifier_interactions ens _ selected different]
  rfl

/-- Every registered ledger of the original verifier retains its exact checked capacity. -/
theorem project_fit {ens : Ensemble F PublicIO}
    {witness : EnsembleWitness (check.install ens)} {balance : Balance F}
    (fit : witness.InteractionsFit balance) : (check.project witness).InteractionsFit balance := by
  intro channel member
  rw [check.project_interactions witness channel (fun eq => check.channel_not_mem ens (eq ▸ member))]
  exact fit channel (List.mem_append_left _ member)

/-- Every registered ledger retains its raw balance on the same projected witness. -/
theorem project_balance {ens : Ensemble F PublicIO}
    {witness : EnsembleWitness (check.install ens)} {balance : Balance F}
    (raw : witness.Balanced balance) : (check.project witness).Balanced balance := by
  intro channel member
  rw [check.project_interactions witness channel (fun eq => check.channel_not_mem ens (eq ▸ member))]
  exact raw channel (List.mem_append_left _ member)

/-- On the fresh channel, the installed ledger is exactly the public check program. -/
theorem installed_check_interactions {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    witness.interactionsWith (check.channel ens) =
      (check.program ens).circuitOperations.interactionValuesWith (check.channel ens)
        (Environment.fromInput witness.publicInput witness.data) := by
  have fresh := check.fresh ens
  have original := VerifierChannel.Fresh.empty_ledger check.name fresh (check.project witness)
  have physical : witness.toTables.interactionsWith (check.channel ens) = [] := by
    simpa only [EnsembleWitness.interactionsWith, EnsembleWitness.verifierInteractionsWith,
      fresh.verifier, List.nil_append, EnsembleWitness.toTables,
      Tables.interactionsWith, project_tables, project_data] using original
  change (ens.verifier.andThen (check.program ens)).circuitOperations.interactionValuesWith (check.channel ens)
    (Environment.fromInput witness.publicInput witness.data) ++
      witness.toTables.interactionsWith (check.channel ens) = _
  rw [Verifier.Program.andThen_values, fresh.verifier, List.nil_append, physical, List.append_nil]

/-- Installation preserves old balance and enforces the new assertions with their exact count bound. -/
theorem project_balanced_iff {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    witness.BalancedChannels ↔
      (check.project witness).BalancedChannels ∧
        check.Checks witness.publicInput witness.data := by
  have fresh := check.fresh ens
  constructor
  · intro balanced
    have own := balanced (check.channel ens) (by simp [install])
    rw [EnsembleWitness.BalancedChannel, check.installed_check_interactions] at own
    refine ⟨?_, (check.program_balanced_iff ens _ _).mp own⟩
    intro selected member
    have different : check.channel ens ≠ selected := by
      intro equal
      exact fresh.unregistered (show check.channel ens ∈ ens.channels from equal ▸ member)
    change BalancedInteractions ((check.project witness).interactionsWith selected)
    rw [check.project_interactions witness selected different]
    exact balanced selected (List.mem_append_left _ member)
  · rintro ⟨original, checked⟩ selected member
    change selected ∈ ens.channels ++ [check.channel ens] at member
    rcases List.mem_append.mp member with member | member
    · have different : check.channel ens ≠ selected := by
        intro equal
        exact fresh.unregistered (show check.channel ens ∈ ens.channels from equal ▸ member)
      change BalancedInteractions (witness.interactionsWith selected)
      rw [← check.project_interactions witness selected different]
      exact original selected member
    · have same : selected = check.channel ens := List.mem_singleton.mp member
      subst selected
      change BalancedInteractions (witness.interactionsWith (check.channel ens))
      rw [check.installed_check_interactions]
      exact (check.program_balanced_iff ens _ _).mpr checked

/-- The new channel has exactly two physical occurrences for each public assertion. -/
theorem installed_check_length {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) :
    (witness.interactionsWith (check.channel ens)).length =
      2 * (check.assertions (varFromOffset PublicIO 0)).length := by
  rw [check.installed_check_interactions]
  change ((Verifier.checkZeros (check.channelName ens) (check.assertions (varFromOffset PublicIO 0))).circuitOperations.interactionValuesWith
    (Verifier.zeroChannel (check.channelName ens)).toRaw _).length = _
  rw [Verifier.checkZeros_values]
  simp [List.length_flatMap, List.map_const', Nat.mul_comm]

/-- At any physical witness, the dedicated assertion ledger fits and balances exactly when
the public checker accepts its committed input and data. -/
theorem own_ledger_iff [ComputableRingChar F] {ens : Ensemble F PublicIO}
    (witness : EnsembleWitness (check.install ens)) (bound : check.CountBound) :
    ((Balance.logUp (F := F)).fits (witness.interactionsWith (check.channel ens)).length ∧
      LogUpBalanced (witness.interactionsWith (check.channel ens))) ↔
      check.Checks witness.publicInput witness.data := by
  constructor
  · rintro ⟨room,raw⟩
    have matched := (Balance.logUp (F := F)).balancedInteractions_of_balanced _ room raw
    rw [check.installed_check_interactions] at matched
    exact (check.program_balanced_iff ens _ _).mp matched
  · intro checked
    constructor
    · rw [check.installed_check_length]
      simpa only [CountBound, Balance.logUp, ComputableRingChar.char_eq, decide_eq_true_eq] using bound
    · rw [check.installed_check_interactions]
      apply Verifier.checkZeros_logUp_of_checks
      exact checked.1

/-- Installing checks preserves the original height-indexed statement and adds their meaning.
The static bound is for the additional check channel; the original height capacity remains checked. -/
theorem statement_iff [ComputableRingChar F] (ens : Ensemble F PublicIO)
    (bound : check.CountBound) (meaning : PublicIO F → Prop)
    (checks : ∀ input data, check.Checks input data ↔ meaning input)
    (input : PublicIO F) (heights : List ℕ) :
    (check.install ens).Statement .logUp input heights ↔
      ens.Statement .logUp input heights ∧ meaning input := by
  constructor
  · rintro ⟨fit, witness, same, sameHeights, constraints, balanced⟩
    have fits : witness.InteractionsFit .logUp :=
      (witness.interactionsFit_iff .logUp).mp (sameHeights ▸ fit)
    have logical := EnsembleWitness.balancedChannels_of_balanced fits balanced
    obtain ⟨_, checked⟩ := (check.project_balanced_iff witness).mp logical
    have oldFits := check.project_fit fits
    have oldBalanced := check.project_balance balanced
    refine ⟨⟨?_, check.project witness, same, sameHeights, constraints, oldBalanced⟩, ?_⟩
    · rw [← sameHeights]
      exact ((check.project witness).interactionsFit_iff .logUp).mpr oldFits
    · exact same ▸ (checks ..).mp checked
  · rintro ⟨⟨fit, witness, same, sameHeights, constraints, balanced⟩, spec⟩
    have fits : witness.InteractionsFit .logUp :=
      (witness.interactionsFit_iff .logUp).mp (sameHeights ▸ fit)
    have checked : check.Checks witness.publicInput witness.data :=
      (checks ..).mpr (same ▸ spec)
    have own := (check.own_ledger_iff (check.lift witness) bound).mpr checked
    have newFits : (check.lift witness).InteractionsFit .logUp := by
      intro channel member
      change channel ∈ ens.channels ++ [check.channel ens] at member
      rcases List.mem_append.mp member with old | added
      · have different : check.channel ens ≠ channel := by
          intro equal
          exact check.channel_not_mem ens (equal ▸ old)
        rw [← check.project_interactions (check.lift witness) channel different]
        exact fits channel old
      · obtain rfl := List.mem_singleton.mp added
        exact own.1
    have newBalanced : (check.lift witness).Balanced .logUp := by
      intro channel member
      change channel ∈ ens.channels ++ [check.channel ens] at member
      rcases List.mem_append.mp member with old | added
      · have different : check.channel ens ≠ channel := by
          intro equal
          exact check.channel_not_mem ens (equal ▸ old)
        change LogUpBalanced ((check.lift witness).interactionsWith channel)
        rw [← check.project_interactions (check.lift witness) channel different]
        exact balanced channel old
      · obtain rfl := List.mem_singleton.mp added
        exact own.2
    refine ⟨?_, check.lift witness, same, sameHeights, constraints, newBalanced⟩
    rw [← sameHeights]
    exact ((check.lift witness).interactionsFit_iff .logUp).mpr newFits

end PublicVerifier
end Clean.Air.Flat
