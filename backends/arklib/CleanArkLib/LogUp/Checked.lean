module

public import CleanArkLib.LogUp.Dense
public import ArkLib.ProofSystem.Sumcheck.Checked

/-! # LogUp claims as ArkLib checked Sumcheck instances

The formal polynomial serves as the mathematical input oracle. Dense
round messages, folds and final evaluation all agree with this same oracle.
In particular the prover has no choice of the polynomial after the verifier
has derived the two public columns and received the fixed helper.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open CPoly Interactive Interaction

variable {F : Type} [FiniteField F] {n : ℕ}

/-- The two points of the Boolean grid, in little-endian order. -/
def grid (F : Type) [NatCast F] : Fin 2 → F := fun i => i

/-- The unique degree-bounded oracle determined by the authenticated data,
the helper and the batch challenge. The dense algorithms avoid constructing
the multivariate coefficient expansion. -/
noncomputable def Claim.input (q : Claim F n) : Sumcheck.Input F 5 n :=
  ⟨toCMvPolynomial q.summand, fun i => by
    rw [congrFun (degreeOf_equiv (S := F) (p := toCMvPolynomial q.summand)) i,
      fromCMvPolynomial_toCMvPolynomial]
    exact q.degreeOf_summand i⟩

/-- The formal input transports the entire summand. -/
theorem Claim.from_input (q : Claim F n) :
    fromCMvPolynomial q.input.val = q.summand := fromCMvPolynomial_toCMvPolynomial

/-- Evaluation of the oracle is executable on the original dense columns. -/
theorem Claim.eval_input (q : Claim F n) (x : Fin n → F) :
    q.input.val.eval x = q.evaluate x := by
  rw [eval_equiv, from_input, evaluate_eq]

/-- Invoke the standard oracle summand with its mandatory final check. -/
abbrev script (F : Type) [FiniteField F] (n : ℕ) :=
  (Sumcheck.oracleSummand F 5).checkedSumcheck (grid F)
    (Sumcheck.Summand.FinalEval.oracleSummand 5) n

/-- The input language of the checked script is precisely the LogUp claim. -/
theorem Claim.mem_language_iff (q : Claim F n) :
    (((0 : F), ()), q.input) ∈ (Sumcheck.oracleSummand F 5).language (grid F) n ↔ q.Valid := by
  refine ((Sumcheck.oracleSummand F 5).mem_language (grid F) (k := n) 0 () q.input).trans ?_
  change (∑ x : Fin n → Fin 2, q.input.val.eval (grid F ∘ x)) = 0 ↔ _
  simp only [eval_equiv, from_input, Valid]
  rfl

/-- The fast honest polynomial is ArkLib's round message, including its
coefficient representation, for arbitrary input data. -/
theorem Claim.roundMessage_eq (q : Claim F (n + 1)) :
    q.roundMessage = Sumcheck.roundMessage 5 (grid F) q.input := by
  apply Subtype.ext
  apply CompPoly.CPolynomial.toPoly_injective
  change q.roundPolynomial.toPoly = (Sumcheck.roundPolynomial (grid F) q.input.val).toPoly
  rw [roundPolynomial_toPoly, Sumcheck.roundPolynomial_toPoly, from_input]
  rfl

/-- The next dense layer represents ArkLib's exact virtual oracle after a
challenge. This also justifies recomputing each later message by dense folding. -/
theorem Claim.input_fold (q : Claim F (n + 1)) (r : F) :
    (q.fold r).input = (Sumcheck.fixFirstVar (deg := 5) r).f q.input := by
  apply Subtype.ext
  apply fromCMvPolynomial_injective
  change fromCMvPolynomial (q.fold r).input.val =
    fromCMvPolynomial (CMvPolynomial.partialEvalFirst r q.input.val)
  rw [from_input, summand_fold, CMvPolynomial.partialEvalFirst,
    CMvPolynomial.fromCMvPolynomial_bind₁, from_input]
  change MvPolynomial.eval₂ MvPolynomial.C _ _ = _
  refine congrArg (fun f => MvPolynomial.eval₂ MvPolynomial.C f q.summand) (funext fun j => ?_)
  cases j using Fin.cases with
  | zero => simp [CMvPolynomial.fromCMvPolynomial_C]
  | succ j => simp [CMvPolynomial.fromCMvPolynomial_X]

end CleanArkLib.LogUp
