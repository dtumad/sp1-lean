module

public import CleanArkLib.LogUp.Claim
public import ArkLib.Data.Probability.Instances
public import VCVio.EvalDist.ProbabilityBounds

/-! # A stateful reduction from signed channel balance to checked Sumcheck

The ledger is fixed for every repetition. The prover may choose the complete
helper table as any randomized function of its private state and the tuple
challenge. It may then use its saved state during Sumcheck, and keep arbitrary
state for the next repetition. The verifier samples a new batch vector only
after receiving this table. Acceptance requires every repetition to succeed.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Clean.Air.Flat.LogUpCircuit
open OracleComp
open scoped ENNReal ProbabilityTheory

variable {F S T : Type} {w k n : ℕ}

/-- A prover's first move and a continuation running the checked Sumcheck
experiment. The continuation receives a statement assembled by the verifier.
The bound on its decision for each false statement is charged separately. -/
structure Stage (F : Type) (w n : ℕ) (S T : Type) where
  auxiliary : S → (Fin (w + 1) → F) → ProbComp (Column F n × T)
  finish : T → Claim F n → ProbComp (Bool × S)

/-- Run all trials, including those following a rejection. State may include
the complete history and coins of the previous trials. -/
def consecutive (step : S → ProbComp (Bool × S)) : ℕ → S → ProbComp (Bool × S)
  | 0, s => pure (true, s)
  | m + 1, s => do
    let r ← step s
    (fun t => (r.1 && t.1, t.2)) <$> consecutive step m r.2

/-- A bound uniform over private state composes multiplicatively. No
independence of the prover messages or the decisions is assumed. -/
theorem consecutive_le (step : S → ProbComp (Bool × S)) {ε : ℝ≥0∞}
    (bound : ∀ s, Pr{let r ← step s}[r.1] ≤ ε) (m : ℕ) (s : S) :
    Pr{let r ← consecutive step m s}[r.1] ≤ ε ^ m := by
  induction m generalizing s with
  | zero => simp [consecutive]
  | succ m ih =>
    rw [consecutive, pow_succ']
    refine le_trans (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun r => r.1 = true) _
      (ε := ε ^ m) ?_ ?_) (mul_le_mul_left (bound s) _)
    · intro r hr
      rw [prEvent_map]
      simpa only [hr, Bool.true_and] using ih r.2
    · intro r hr
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun _ ha => hr (Bool.and_eq_true _ _ |>.mp ha).1

/-- Trials with perfect completeness preserve it after sequential repetition. -/
theorem consecutive_perfect (step : S → ProbComp (Bool × S))
    (complete : ∀ s, Pr{let r ← step s}[r.1] = 1) (m : ℕ) (s : S) :
    Pr{let r ← consecutive step m s}[r.1] = 1 := by
  induction m generalizing s with
  | zero => simp [consecutive]
  | succ m ih =>
    rw [consecutive]
    refine le_antisymm (prEvent_le_one _) ?_
    calc
      (1 : ℝ≥0∞) = 1 * 1 := (one_mul _).symm
      _ ≤ _ := by
        refine mul_le_prEvent_bind_of_forall _ _ _ _ (complete s).ge ?_
        intro r hr
        rw [prEvent_map]
        simpa only [hr, Bool.true_and] using (ih r.2).ge

variable [FiniteField F]

/-- For valid ledgers the prover only needs to run the honest Sumcheck
algorithm on the claim computed from the canonical helper. -/
def honest (room : k ≤ 2 ^ n) (x : Input w k F) (check : Claim F n → ProbComp Bool) :
    Stage F w n Unit Unit where
  auxiliary _ r := pure ((columns room x r).honest, ())
  finish _ q := (fun b => (b, ())) <$> check q

variable [SampleableType F]

/-- The two independent challenges are separated by the helper oracle. -/
def Stage.trial (stage : Stage F w n S T) (room : k ≤ 2 ^ n) (x : Input w k F)
    (s : S) : ProbComp (Bool × S) := do
  let r ← $ᵗ (Fin (w + 1) → F)
  let opened ← stage.auxiliary s r
  let a ← $ᵗ (Fin (n + 1) → F)
  stage.finish opened.2 ⟨columns room x r, opened.1, a⟩

/-- The honest prover succeeds with probability one, including when the
first draw lands on a pole. There is no retry condition. -/
theorem honest_perfect (room : k ≤ 2 ^ n) {x : Input w k F} (balanced : Balanced x)
    (check : Claim F n → ProbComp Bool)
    (complete : ∀ q, q.Valid → Pr{let b ← check q}[b] = 1) (m : ℕ) :
    Pr{let r ← consecutive ((honest room x check).trial room x) m ()}[r.1] = 1 := by
  apply consecutive_perfect
  intro s
  simp only [Stage.trial, honest, pure_bind]
  refine prEvent_bind_eq_of_forall_eq _ (by simp) _ _ fun r => ?_
  refine prEvent_bind_eq_of_forall_eq _ (by simp) _ _ fun a => ?_
  rw [prEvent_map]
  exact complete _ (honest_valid room balanced r a)

variable [Fintype F]

/-- False acceptance for one round, separated into the pole/numerator,
batching and Sumcheck terms. -/
theorem Stage.trial_le (stage : Stage F w n S T) (room : k ≤ 2 ^ n) {x : Input w k F}
    (bad : ¬ Balanced x) {ε : ℝ≥0∞}
    (bound : ∀ t q, ¬ q.Valid → Pr{let out ← stage.finish t q}[out.1] ≤ ε) (s : S) :
    Pr{let out ← stage.trial room x s}[out.1] ≤
      ((k - 1 + k : ℕ) : ℝ≥0∞) / Fintype.card F + (((n + 1 : ℕ) : ℝ≥0∞) / Fintype.card F + ε) := by
  have first := prEvent_eval_eq_zero_univ_le_div (exceptional x) (exceptional_ne_zero bad)
    (degree_exceptional x)
  unfold Stage.trial
  refine (prEvent_bind_le_prEvent_add _ _ (fun r => MvPolynomial.eval r (exceptional x) = 0) _
    ?_).trans (add_le_add first le_rfl)
  intro r h
  refine prEvent_bind_le_of_forall_le _ _ _ fun opened => ?_
  let c := columns room x r
  have second := prEvent_eval_eq_zero_univ_le_div (c.batchPolynomial opened.1)
    (batchPolynomial_ne_zero room x r h _) (c.degree_batchPolynomial _)
  refine (prEvent_bind_le_prEvent_add _ _
    (fun a => MvPolynomial.eval a (c.batchPolynomial opened.1) = 0) _ ?_).trans
    (add_le_add second le_rfl)
  intro a ha
  apply bound
  intro valid
  exact ha ((Claim.sum_eq_eval ⟨c, opened.1, a⟩).symm.trans valid)

/-- For degree-five Sumcheck, the total per-trial numerator is bounded by
`2k + 6n`, counting every original ledger position, including zeros. -/
theorem Stage.false_acceptance (stage : Stage F w n S T) (room : k ≤ 2 ^ n)
    {x : Input w k F} (bad : ¬ Balanced x)
    (bound : ∀ t q, ¬ q.Valid → Pr{let out ← stage.finish t q}[out.1] ≤
      ((5 * n : ℕ) : ℝ≥0∞) / Fintype.card F) (m : ℕ) (s : S) :
    Pr{let out ← consecutive (stage.trial room x) m s}[out.1] ≤
      (((2 * k + 6 * n : ℕ) : ℝ≥0∞) / Fintype.card F) ^ m := by
  refine consecutive_le _ (fun state => (stage.trial_le room bad bound state).trans ?_) m s
  have positive : 0 < k := by
    by_contra h
    exact bad fun i => (h (Nat.zero_lt_of_lt i.isLt)).elim
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← Nat.cast_add, ← Nat.cast_add,
    show k - 1 + k + (n + 1 + 5 * n) = 2 * k + 6 * n by omega]

end CleanArkLib.LogUp
