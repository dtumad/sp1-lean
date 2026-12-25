module

public import CleanArkLib.ChannelBalance
public import CleanArkLib.CommittedCheck
public import CleanArkLib.Table
public import ToClean.Air.ChannelChallenges

/-! # Commit, challenge and open for exact-height tables

The ensemble, height vector and header are public before the commitment. Opening
reveals the entire row assignment. The verifier checks local constraints exactly,
including fixed columns and finite lookups. Only channel balance is randomized.
Each round uses a shared challenge and Clean's prefix assertion on every channel.
-/

@[expose] public section

open Clean

namespace CleanArkLib.CommittedTables
open Air.Flat EnsembleWiring LogUpCircuit OracleComp
open scoped ENNReal

/-- One message contains every physical row, in table order. -/
abbrev Rows (F : Type) := List (List (Array F))

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
  {ens : Ensemble F P} (d : EnsembleCheck ens) (hs : Vector Nat ens.tables.length) (header : P F)

/-- Select all physical occurrences, before evaluating their weights. -/
def occurrences (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) (ch : RawChannel F) :=
  (ledger ens hs).filter fun i => i.channel.name == ch.name

/-- The largest channel degree is determined entirely by public data. -/
def degreeBound (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) :=
  channelMaximum ens fun ch => ens.interactionCount ch.name hs.toList - 1

variable [ComputableRingChar F]

/-- Deterministic truth is the exact ArkLib relation on the opened cells. -/
def Valid (rows : Rows F) : Prop := (TableSystem.system d).satisfies hs header () rows

/-- Prefixes may depend on all challenges. Every scan reads the same committed rows. -/
def Passes {rounds : Nat} (rows : Rows F) (rs : Fin rounds → Fin (challengeWidth ens) → F) : Prop :=
  TableSystem.Local d hs header rows ∧ ∀ ch : {c // c ∈ ens.channels},
    let xs := occurrences ens hs ch.val
    ∃ shape : ∀ i ∈ xs, i.channel.arity = ch.val.arity, ∀ j,
      ∃ t, (Fingerprint.circuit (F := F) ch.val.arity xs.length).Spec
        (Vector.ofFn (rs j ∘ challengeIndex ens ch), TableSystem.inputs xs shape (pack header rows), t)

/-- A valid opening passes every possible challenge, including a zero factor. -/
theorem passes_of_valid {rows : Rows F} (valid : Valid d hs header rows) {rounds : Nat}
    (rs : Fin rounds → Fin (challengeWidth ens) → F) : Passes d hs header rows rs := by
  refine ⟨valid.1, fun ch => ?_⟩
  obtain ⟨shape, zero⟩ := valid.2 ch.val ch.property
  refine ⟨shape, fun j => ?_⟩
  simp [Fingerprint.circuit, Fingerprint.check_eq_eval, occurrences, zero]

variable [Fintype F] [SampleableType F]

/-- If any opening can pass then its local checks and channel shapes hold. An invalid
opening must therefore have a nonzero channel polynomial fixed before sampling. -/
theorem fixed_falseAcceptance {rows : Rows F} (bad : ¬ Valid d hs header rows) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)}[Passes d hs header rows rs] ≤
      ((degreeBound ens hs : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  classical
  by_cases possible : ∃ rs : Fin rounds → Fin (challengeWidth ens) → F, Passes d hs header rows rs
  · obtain ⟨_, localChecks, checks⟩ := possible
    have broken : ¬ ∀ ch ∈ ens.channels, TableSystem.Balance ch (ledger ens hs) (pack header rows) :=
      fun balanced => bad ⟨localChecks, balanced⟩
    obtain ⟨c, failure⟩ := not_forall.mp broken
    obtain ⟨member, failure⟩ := not_forall.mp failure
    let ch : {c // c ∈ ens.channels} := ⟨c, member⟩
    obtain ⟨shape, _⟩ := checks ch
    have nz : Fingerprint.polynomial (TableSystem.inputs (occurrences ens hs c) shape (pack header rows)) ≠ 0 :=
      fun zero => failure ⟨shape, zero⟩
    refine (prEvent_mono _ _ _ ?_).trans (repeatedChannelBound
      (challengeIndex ens ch) (Fin.castLE_injective _) nz
      (degree := degreeBound ens hs) ?_ rounds)
    · intro rs passed j
      obtain ⟨_, scan⟩ := passed.2 ch
      simpa [Fingerprint.circuit, Fingerprint.check_eq_eval, Function.comp_def] using scan j
    · rw [occurrences, ledger_count]
      exact le_channelMaximum ens (fun k => ens.interactionCount k.name hs.toList - 1) ch
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun r h => possible ⟨r, h⟩)).le.trans zero_le

variable {PP C D S : Type} (cs : CommitmentScheme PP (Rows F) C D) (rounds : Nat)

/-- Adaptive, randomized openings pay the exact fixed-message error plus the binding loss. -/
theorem falseAcceptance_le (a : CommittedCheck.Prover PP (Rows F) C D S
    (Fin rounds → Fin (challengeWidth ens) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let p := CommittedCheck.falseAcceptance cs a draw (Valid d hs header) (Passes d hs header)
    p.toReal ≤ (((degreeBound ens hs : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal :=
  CommittedCheck.falseAcceptance_le cs a _ _ _
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by exact_mod_cast Fintype.card_ne_zero)))
    (fun _ bad => fixed_falseAcceptance d hs header bad rounds)

/-- On an unsatisfiable public statement the same bound holds for acceptance itself. -/
theorem falseStatement (impossible : ∀ rows, ¬ Valid d hs header rows)
    (a : CommittedCheck.Prover PP (Rows F) C D S (Fin rounds → Fin (challengeWidth ens) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    Pr{let o ← CommittedCheck.start cs a >>= CommittedCheck.resume cs a draw}[
      o.verified = true ∧ Passes d hs header o.message o.challenge].toReal ≤
      (((degreeBound ens hs : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
        Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  have event : CommittedCheck.Wins (Valid d hs header) (Passes d hs header) =
      fun o : CommittedCheck.Response (Fin rounds → Fin (challengeWidth ens) → F) (Rows F) D =>
        o.verified = true ∧ Passes d hs header o.message o.challenge := by
    funext o
    simp [CommittedCheck.Wins, impossible]
  simpa only [CommittedCheck.falseAcceptance, event] using falseAcceptance_le d hs header cs rounds a

omit [Fintype F] in
/-- A perfectly correct scheme accepts an honest opening of a satisfying assignment surely. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (rows : Rows F)
    (good : Valid d hs header rows) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let h := CommittedCheck.honest cs rows
    Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
      o.verified = true ∧ o.message = rows ∧ Passes d hs header o.message o.challenge] = 1 :=
  CommittedCheck.honest_perfectCompleteness cs _ correct rows _ (passes_of_valid d hs header good)

end CleanArkLib.CommittedTables
