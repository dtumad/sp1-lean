module

public import CleanArkLib.LogUp.Fold
public import ArkLib.Data.MvPolynomial.EvalExcept
public import CompPoly.Univariate.ToPoly.Degree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Prover round messages from dense columns

Each adjacent pair determines an affine restriction in the first variable.
Combining four such restrictions and summing them produces a univariate
polynomial of degree at most five. Neither the honest prover nor the final
evaluator ever expands a multivariate polynomial into monomials.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open MvPolynomial CompPoly

variable {F : Type} [FiniteField F] {n : ℕ}

/-- The affine polynomial through each consecutive pair of Boolean values. -/
def Column.line (v : Column F (n + 1)) (j : Fin (2 ^ n)) : CPolynomial F :=
  let a := v[2 * j.val]'(by omega)
  let b := v[2 * j.val + 1]'(by omega)
  CPolynomial.C (b - a) * CPolynomial.X + CPolynomial.C a

private theorem index_cons (b : Fin 2) (x : Fin n → Fin 2) :
    (finFunctionFinEquiv (Fin.cons b x : Fin (n + 1) → Fin 2)).val =
      2 * (finFunctionFinEquiv x).val + b.val := by
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  rw [add_comm, Finset.mul_sum]
  exact congrArg (· + b.val) (Finset.sum_congr rfl fun i _ => mul_left_comm ..)

private theorem eval_cube_cons (v : Column F (n + 1)) (b : Fin 2) (x : Fin n → Fin 2) :
    eval (Fin.cons (b : F) (x : Fin n → F)) (extension v) =
      v[2 * (finFunctionFinEquiv x).val + b.val]'(by omega) := by
  have point : (Fin.cons (b : F) (x : Fin n → F) : Fin (n + 1) → F) =
      ((Fin.cons b x : Fin (n + 1) → Fin 2) : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [point, extension, MLE', MLE_eval_zeroOne]
  simp only [Function.comp_apply, Fin.getElem_fin, index_cons]

private theorem interpolate {p : Polynomial F} (h : p.natDegree ≤ 1) :
    Polynomial.C (p.eval 1 - p.eval 0) * Polynomial.X + Polynomial.C (p.eval 0) = p := by
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one h
  simp

/-- Adjacent-pair interpolation equals the formal restriction polynomial.
The proof works in small characteristic as well. -/
theorem Column.line_toPoly (v : Column F (n + 1)) (x : Fin n → Fin 2) :
    (v.line (finFunctionFinEquiv x)).toPoly =
      (extension v).evalExcept (0 : Fin (n + 1)) (x : Fin n → F) := by
  have degree := (natDegree_evalExcept_le (0 : Fin (n + 1)) (x : Fin n → F)
    (extension v)).trans (MLE_degreeOf _ _)
  refine Eq.trans ?_ (interpolate degree)
  have atZero := eval_cube_cons v 0 x
  have atOne := eval_cube_cons v 1 x
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at atZero atOne
  simp only [line, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
    CPolynomial.X_toPoly, eval_evalExcept, Fin.insertNth_zero', atOne, atZero]

private theorem extension_lagrange (z : Fin n → F) :
    extension (CMlPolynomialEval.lagrangeBasis (Vector.ofFn z)) = eqPolynomial z := by
  refine eq_of_degreeOf_le_one_of_eval_zeroOne_eq _ _ (MLE_degreeOf _)
    (eqPolynomial_degreeOf _) fun x => ?_
  rw [← Column.evalMle_eq, CMlPolynomialEval.eval_mle_eq_eval]
  change CMlPolynomialEval.eqTilde (Vector.ofFn z) (Vector.ofFn (x : Fin n → F)) =
    eqTilde z (x : Fin n → F)
  simp [CMlPolynomialEval.eqTilde_eq_prod, eqTilde_eq_prod]

private theorem fold_add {R : Type} [AddCommMonoid R] (m : ℕ) (f : Fin m → R) :
    Fin.foldl m (fun a i => a + f i) 0 = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

/-- The honest prover sends one low-degree univariate polynomial. -/
def Claim.roundPolynomial (q : Claim F (n + 1)) : CPolynomial F :=
  let e : Column F (n + 1) := CMlPolynomialEval.lagrangeBasis (Vector.ofFn (q.batch ∘ Fin.succ))
  Fin.foldl (2 ^ n) (fun p j =>
    p + combine (q.columns.denominator.line j) (q.columns.weight.line j)
      (q.auxiliary.line j) (CPolynomial.C (q.batch 0) * e.line j)) 0

private theorem restriction_combine (d w u e : MvPolynomial (Fin (n + 1)) F) (a : F)
    (x : Fin n → F) :
    (combine d w u (C a * e)).evalExcept (0 : Fin (n + 1)) x =
      combine (d.evalExcept (0 : Fin (n + 1)) x) (w.evalExcept (0 : Fin (n + 1)) x) (u.evalExcept (0 : Fin (n + 1)) x)
        (Polynomial.C a * e.evalExcept (0 : Fin (n + 1)) x) := by
  simp only [evalExcept_eq_eval₂_insertNth, ← coe_eval₂Hom, combine, map_add, map_mul,
    map_pow, map_sub, eval₂Hom_C]

/-- The computable polynomial agrees coefficient-for-coefficient with
the line-sum polynomial in ArkLib's Sumcheck. -/
theorem Claim.roundPolynomial_toPoly (q : Claim F (n + 1)) :
    q.roundPolynomial.toPoly =
      ∑ x : Fin n → Fin 2, q.summand.evalExcept (0 : Fin (n + 1)) (x : Fin n → F) := by
  rw [roundPolynomial, fold_add, CPolynomial.toPoly_sum, ← Equiv.sum_comp finFunctionFinEquiv]
  apply Finset.sum_congr rfl
  intro x _
  rw [summand, restriction_combine]
  simp only [combine, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
    CPolynomial.toPoly_sub, CPolynomial.C_toPoly, Column.line_toPoly, extension_lagrange]

/-- The prover message satisfies the verifier's degree bound. -/
theorem Claim.roundPolynomial_degree_le (q : Claim F (n + 1)) :
    q.roundPolynomial.degree ≤ ((5 : ℕ) : WithBot ℕ) := by
  rw [CPolynomial.degree_toPoly, roundPolynomial_toPoly]
  apply Polynomial.natDegree_le_iff_degree_le.mp
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_evalExcept_le ..).trans (q.degreeOf_summand _)

/-- The exact coefficient-array representation used for degree-five Sumcheck. -/
abbrev Message (F : Type) [CommSemiring F] :=
  {p : CPolynomial F // p.degree ≤ ((5 : ℕ) : WithBot ℕ)}

/-- The honest message packages its proof of the degree check. -/
def Claim.roundMessage (q : Claim F (n + 1)) : Message F :=
  ⟨q.roundPolynomial, q.roundPolynomial_degree_le⟩

/-- At each challenge, the message evaluates to the next layer's Boolean sum. -/
theorem Claim.roundMessage_eval (q : Claim F (n + 1)) (r : F) :
    q.roundMessage.val.evalHorner r =
      ∑ x : Fin n → Fin 2, eval (x : Fin n → F) (q.fold r).summand := by
  rw [roundMessage, CPolynomial.eval_horner_eq_eval, CPolynomial.eval_toPoly]
  simp only [roundPolynomial_toPoly, Polynomial.eval_finsetSum, eval_evalExcept,
    Fin.insertNth_zero', eval_fold]

end CleanArkLib.LogUp
