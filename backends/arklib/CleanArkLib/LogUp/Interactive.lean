module

public import CleanArkLib.LogUp.Checked
public import CleanArkLib.LogUp.Protocol

/-! # Interactive signed balance with checked Sumcheck

Every repeated trial reaches ArkLib's verifier with a fixed polynomial
oracle. Its non-adaptive soundness applies conditionally, after the helper
and both challenges have fixed the claim. The prover's strategy and private
state may depend on this entire history.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Clean.Air.Flat.LogUpCircuit Interactive Interaction OracleComp
open scoped ENNReal NNReal ProbabilityTheory

variable {F S T : Type} [FiniteField F] {w k n : ℕ}

/-- One degree-five message followed by one field challenge in each round. -/
abbrev moves (F : Type) [FiniteField F] (n : ℕ) :=
  Sumcheck.checkedSumcheckProtocolSpec F 5 n

/-- Any prover, with private coins and a transcript-dependent private output.
The output and transcript determine the state for the next trial. -/
structure Play (F : Type) [FiniteField F] (n : ℕ) (S : Type) where
  Output : OracleTranscript (moves F n) → Type
  prover : OracleProverStrategy unifSpec (moves F n) Output
  next : ∀ tr, Output tr → S

variable [SampleableType F]

/-- Every Sumcheck challenge is drawn uniformly from the field. -/
def challenges (F : Type) [FiniteField F] [SampleableType F] (n : ℕ) :
    StatefulOracle unifSpec (challengeSpec oracleRoles (moves F n)) :=
  .ofStateless ⟨Choreo.uniformDraw (moves F n)⟩

/-- Run the checked ArkLib verifier with target zero. The only private state
carried across trials comes from the prover's own output and transcript. -/
noncomputable def Play.run (p : Play F n S) (q : Claim F n) : ProbComp (Bool × S) :=
  (fun out => (out.2.2.isSome, p.next out.1 out.2.1)) <$>
    (challenges F n).experiment ((Choreo.oracleVerifier (script F n)).run (0, ()) q.input p.prover)

/-- The adaptive helper and the Sumcheck strategy together specify all the
prover's choices. The checked verifier always uses the derived claim. -/
noncomputable def checkedStage
    (helper : S → (Fin (w + 1) → F) → ProbComp (Column F n × T))
    (play : T → Claim F n → Play F n S) : Stage F w n S T where
  auxiliary := helper
  finish t q := (play t q).run q

/-- The scripted honest prover, with no retained state. -/
noncomputable def Claim.honestPlay (q : Claim F n) : Play F n Unit where
  Output _ := OracleVerifier.Output Unit OracleBundle.empty × Unit
  prover := Choreo.oracleProver (script F n) (0, ()) q.input ()
  next _ _ := ()

/-- The checked verifier accepts the honest strategy on a true claim. -/
theorem Claim.honestPlay_perfect (q : Claim F n) (valid : q.Valid) :
    Pr{let out ← q.honestPlay.run q}[out.1] = 1 := by
  let : MeasurableSpace (Outcome oracleRoles (moves F n) q.honestPlay.Output
    (OracleVerifier.Output Unit OracleBundle.empty)) := ⊤
  have h := (Sumcheck.oracleSummand F 5).checkedSumcheck_completeness (grid F)
    (Sumcheck.Summand.FinalEval.oracleSummand 5) n (challenges F n)
    ((0, ()), q.input) () (q.mem_language_iff.mpr valid)
  rw [tsub_zero] at h
  rw [Play.run, prEvent_map]
  refine le_antisymm (prEvent_le_one _) ?_
  rw [prEvent_eq_evalDist_of_discrete]
  refine h.trans (MeasureTheory.measure_mono ?_)
  intro out h
  obtain ⟨stmt, hv, _⟩ := OutputJudgement.ofPair_honest_iff.mp h
  exact Option.isSome_iff_exists.mpr ⟨stmt, hv⟩

/-- Perfect completeness of the full repeated protocol for every signed
balanced ledger. There is no exception for zero denominators. -/
theorem checked_perfect (room : k ≤ 2 ^ n) {x : Input w k F} (balanced : Balanced x) (m : ℕ) :
    Pr{let out ← consecutive ((checkedStage
      (fun (_ : Unit) r => pure ((columns room x r).honest, ()))
      (fun _ q => q.honestPlay)).trial room x) m ()}[out.1] = 1 := by
  apply consecutive_perfect
  intro s
  simp only [Stage.trial, checkedStage, pure_bind]
  refine prEvent_bind_eq_of_forall_eq _ (by simp) _ _ fun r => ?_
  refine prEvent_bind_eq_of_forall_eq _ (by simp) _ _ fun a => ?_
  exact Claim.honestPlay_perfect _ (honest_valid room balanced r a)

variable [Fintype F]

/-- ArkLib's checked Sumcheck soundness in the probability notation of the
outer reduction. The bound is uniform in the prover, including its outputs. -/
theorem Play.run_le (p : Play F n S) (q : Claim F n) (bad : ¬ q.Valid) :
    Pr{let out ← p.run q}[out.1] ≤ ((5 * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hs := (Sumcheck.oracleSummand F 5).checkedSumcheck_nonAdaptiveSoundness (grid F)
    (Sumcheck.Summand.FinalEval.oracleSummand 5) n
  rw [OracleVerifier.nonAdaptiveSoundness, OracleVerifier.nonAdaptiveSoundnessUsing,
    OracleVerifier.nonAdaptiveSoundness_iff] at hs
  have b := hs p.Output ((0, ()), q.input) (mt q.mem_language_iff.mp bad) p.prover
  let : MeasurableSpace (Outcome oracleRoles (moves F n) p.Output
    (OracleVerifier.Output Unit OracleBundle.empty)) := ⊤
  rw [run, prEvent_map, prEvent_eq_evalDist_of_discrete, Nat.cast_mul, ENNReal.mul_div_right_comm]
  simpa only [challenges, script, Choreo.challengeQueryImpl_eq_uniformDraw, Option.isSome_iff_exists, Set.mem_univ, and_true,
    ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := F))),
    ENNReal.coe_natCast, mul_comm] using b

/-- Soundness against an arbitrary sequence of adaptive helpers and ArkLib
strategies on one fixed unbalanced ledger. -/
theorem checked_false_acceptance
    (helper : S → (Fin (w + 1) → F) → ProbComp (Column F n × T))
    (play : T → Claim F n → Play F n S) (room : k ≤ 2 ^ n)
    {x : Input w k F} (bad : ¬ Balanced x) (m : ℕ) (s : S) :
    Pr{let out ← consecutive ((checkedStage helper play).trial room x) m s}[out.1] ≤
      (((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ m :=
  (checkedStage helper play).false_acceptance room bad
    (fun t q h => (play t q).run_le q h) m s

end CleanArkLib.LogUp
