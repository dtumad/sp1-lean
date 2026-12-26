module

public import CleanArkLib.LogUp.Round

/-! # A dense prover and a full-disclosure verifier

The executable functions take the challenge tape explicitly. At round `i`,
the prover computes a degree-bounded message on the layer fixed by the first
`i` challenges and only then folds this layer at the next challenge. The
verifier reads the polynomial coefficients and at the end evaluates the
original summand. Acceptance offers no residual evaluation claim to supply.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open MvPolynomial

variable {F : Type} [FiniteField F] {n : ℕ}

/-- Evaluate the two Boolean endpoints of a bounded coefficient message. -/
def endpoints (g : Message F) : F := g.val.evalHorner 0 + g.val.evalHorner 1

/-- All round checks, including equality to the final evaluation. -/
def checks (final : F) :
    {m : ℕ} → F → (Fin m → Message F) → (Fin m → F) → Bool
  | 0, target, _, _ => decide (final = target)
  | _ + 1, target, g, r =>
    decide (endpoints (g 0) = target) &&
      checks final ((g 0).val.evalHorner (r 0)) (g ∘ Fin.succ) (r ∘ Fin.succ)

/-- A materialized sequence. Returning a bare function here lets the compiler
eta-expand the producer and recompute the same early rounds at every read. -/
structure Messages (F : Type) [FiniteField F] (n : ℕ) where
  get : Fin n → Message F

instance : CoeFun (Messages F n) (fun _ => Fin n → Message F) := ⟨Messages.get⟩

/-- Prover messages in draw order. The next step reuses the folded columns. -/
def Claim.prove :
    {m : ℕ} → Claim F m → (Fin m → F) → Messages F m
  | 0, _, _ => ⟨Fin.elim0⟩
  | _ + 1, q, r =>
    let g := q.roundMessage
    let rest := (q.fold (r 0)).prove (r ∘ Fin.succ)
    ⟨Fin.cons g rest.get⟩

/-- The verifier for a target sum. The target of a LogUp claim is zero. -/
def Claim.verify (q : Claim F n) (target : F) (g : Fin n → Message F) (r : Fin n → F) : Bool :=
  checks (q.evaluate r) target g r

/-- The first message is independent of the first challenge and all later ones. -/
theorem Claim.prove_zero (q : Claim F (n + 1)) (r) : q.prove r 0 = q.roundMessage := by
  simp [prove]

/-- The remaining honest messages depend on the first challenge through the
folded layer. -/
theorem Claim.prove_succ (q : Claim F (n + 1)) (r) :
    ((q.prove r).get ∘ Fin.succ) = ((q.fold (r 0)).prove (r ∘ Fin.succ)).get := by
  simp [prove]

/-- A tape replay reveals no future challenge to the honest prover. Its
message at position `i` depends only on the strict prefix of challenges. -/
theorem Claim.prove_prefix (q : Claim F n) (r s : Fin n → F) (i : Fin n)
    (agree : ∀ j, j < i → r j = s j) :
    q.prove r i = q.prove s i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [prove_zero, prove_zero]
    | succ i =>
      change ((q.prove r).get ∘ Fin.succ) i = ((q.prove s).get ∘ Fin.succ) i
      rw [prove_succ, prove_succ, agree 0 (Fin.succ_pos i)]
      exact ih _ _ _ i fun j h => agree j.succ (Fin.succ_lt_succ_iff.mpr h)

/-- A verifier step for arbitrary, possibly adversarial, messages. -/
theorem Claim.verify_succ (q : Claim F (n + 1)) (target : F) (g : Fin (n + 1) → Message F)
    (r : Fin (n + 1) → F) :
    q.verify target g r = (decide (endpoints (g 0) = target) &&
      (q.fold (r 0)).verify ((g 0).val.evalHorner (r 0)) (g ∘ Fin.succ) (r ∘ Fin.succ)) := by
  simp only [verify, checks, evaluate_eq, eval_fold]
  rw [show (Fin.cons (r 0) (r ∘ Fin.succ) : Fin (n + 1) → F) = r from Fin.cons_self_tail r]

/-- The honest message takes the correct sum at the two endpoints. -/
theorem Claim.endpoints_roundMessage (q : Claim F (n + 1)) :
    endpoints q.roundMessage = ∑ x : Fin (n + 1) → Fin 2, eval (x : Fin (n + 1) → F) q.summand := by
  trans ∑ b : Fin 2, ∑ x : Fin n → Fin 2, eval (Fin.cons (b : F) (x : Fin n → F)) q.summand
  · simp [endpoints, Fin.sum_univ_two, roundMessage_eval, eval_fold]
  · rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) _ _ fun ⟨b, x⟩ => ?_
    refine congrArg (fun v => eval v q.summand) ?_
    funext j
    cases j using Fin.cases <;> simp

/-- Honest messages pass the implementation exactly for the actual sum, for
every assignment of challenges. This is independent of the soundness bound
against arbitrary strategies in the interactive experiment. -/
theorem Claim.verify_prove_iff (q : Claim F n) (target : F) (r : Fin n → F) :
    q.verify target (q.prove r) r = true ↔
      (∑ x : Fin n → Fin 2, eval (x : Fin n → F) q.summand) = target := by
  induction n generalizing target with
  | zero =>
    rw [verify, checks, evaluate_eq, Fintype.sum_unique]
    rw [decide_eq_true_eq]
    exact iff_of_eq (congrArg (fun v => eval v q.summand = target) (Subsingleton.elim r _))
  | succ n ih =>
    rw [verify_succ, prove_zero, prove_succ, endpoints_roundMessage,
      Bool.and_eq_true, decide_eq_true_eq, ih, roundMessage_eval, eq_self, and_true]

end CleanArkLib.LogUp
