module

public import ToClean.Air.BalanceScan
public import ArkLib.Data.Probability.Instances
public import VCVio.EvalDist.ProbabilityBounds

/-! # Uniform public challenges for a committed Clean channel ledger

The ledger is an input to the experiment. After the uniform challenge, a prover
can choose any private prefix vector. Clean's assertion uniquely determines
that vector, so its choice does not affect the verifier's error probability.
-/

public section

namespace CleanArkLib
open Clean.Air.Flat.LogUpCircuit Clean.Air.Flat.LogUpCircuit.Fingerprint
open scoped ENNReal ProbabilityTheory
open OracleComp

variable {F : Type} [FiniteField F] [Fintype F] [SampleableType F] {width slots : Nat}

omit [Fintype F] in
/-- The honest prefix scan passes all sampled rounds with probability one. -/
theorem channel_perfectCompleteness {x : Input width slots F} (good : Balanced x) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin (width + 1) → F)}[
      ∀ i, (Fingerprint.circuit (F := F) width slots).Spec
        (Vector.ofFn (rs i), x, prefixes x (rs i))] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro rs _ i
  simpa [Fingerprint.circuit] using check_of_balanced good (rs i)

/-- Probability that any private scan opening passes against a fixed unbalanced ledger. -/
theorem channel_falseAcceptance {x : Input width slots F} (bad : ¬ Balanced x) :
    Pr{let r ← $ᵗ (Fin (width + 1) → F)}[∃ t, (Fingerprint.circuit (F := F) width slots).Spec (Vector.ofFn r, x, t)] ≤
      (slots - 1 : ℕ) / (Fintype.card F : ℝ≥0∞) := by
  classical
  simpa [Fingerprint.circuit, check_eq_eval] using
    prEvent_eval_eq_zero_univ_le_div (polynomial x) (mt (polynomial_eq_zero_iff x).mp bad) (degree_polynomial x)

/-- Independent uniform vectors test the same nonzero polynomial in every round. -/
theorem repeatedPolynomialBound {d degree : Nat} {p : MvPolynomial (Fin d) F}
    (nonzero : p ≠ 0) (bounded : p.totalDegree ≤ degree) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[∀ i, MvPolynomial.eval (rs i) p = 0] ≤
      ((degree : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  classical
  let roots := Finset.univ.filter (fun r : Fin d → F => MvPolynomial.eval r p = 0)
  have count := prEvent_eval_eq_zero_univ_le_div p nonzero bounded
  rw [SampleableType.prEvent_uniformSample] at count
  have amplified := Probability.prob_uniform_pi_mem_finset_eq roots rounds
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at amplified
  exact amplified.le.trans (pow_le_pow_left' count rounds)

/-- A channel may read a prefix of a wider challenge shared by the registry. Injectivity
keeps a nonzero polynomial nonzero. One failed channel suffices, with no union bound. -/
theorem repeatedChannelBound {d degree : Nat} {x : Input width slots F}
    (f : Fin (width + 1) → Fin d) (inj : Function.Injective f) (bad : polynomial x ≠ 0)
    (bound : slots - 1 ≤ degree) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin d → F)}[∀ i, MvPolynomial.eval (rs i ∘ f) (polynomial x) = 0] ≤
      ((degree : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  have nz := mt (MvPolynomial.rename_eq_zero_iff_of_injective (polynomial x) inj).mp bad
  have deg := (MvPolynomial.totalDegree_rename_le f (polynomial x)).trans ((degree_polynomial x).trans bound)
  simpa only [MvPolynomial.eval_rename] using repeatedPolynomialBound nz deg rounds

/-- Independent uniform challenges amplify the bound for the same fixed ledger.
The private scan opening for each round may depend on every challenge. -/
theorem channel_repeatedFalseAcceptance {x : Input width slots F} (bad : ¬ Balanced x) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin (width + 1) → F)}[
      ∀ i, ∃ t, (Fingerprint.circuit (F := F) width slots).Spec (Vector.ofFn (rs i), x, t)] ≤
      ((slots - 1 : ℕ) / (Fintype.card F : ℝ≥0∞)) ^ rounds := by
  simpa [Fingerprint.circuit, check_eq_eval] using
    repeatedPolynomialBound (mt (polynomial_eq_zero_iff x).mp bad) (degree_polynomial x) rounds

/-- An arbitrary randomized prover chooses a ledger before the verifier samples.
Winning means that the ledger is unbalanced and every round admits a scan opening. -/
theorem channel_sampledLedger (choose : ProbComp (Input width slots F)) (rounds : Nat) :
    Pr{let out ← choose >>= fun x =>
      (fun rs => (x, rs)) <$> ($ᵗ (Fin rounds → Fin (width + 1) → F))}[
      ¬ Balanced out.1 ∧ ∀ i, ∃ t,
        (Fingerprint.circuit (F := F) width slots).Spec (Vector.ofFn (out.2 i), out.1, t)] ≤
      ((slots - 1 : ℕ) / (Fintype.card F : ℝ≥0∞)) ^ rounds := by
  apply prEvent_bind_le_of_forall_le
  intro x
  rw [prEvent_map]
  by_cases h : Balanced x
  · simp [h]
  · simpa [h] using channel_repeatedFalseAcceptance h rounds

end CleanArkLib
