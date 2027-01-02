module

public import CleanArkLib.LogUp.Claim
public import ArkLib.ToCompPoly.Multilinear.Basic
public import ArkLib.Data.MvPolynomial.RestrictDegree
public import CompPoly.Multilinear.ArrayKernels

/-! # Folding a LogUp claim

The prover stores three Boolean evaluation arrays and a batch vector. One
challenge halves all three arrays with CompPoly's little-endian interpolation
step and updates the scalar coefficient of the equality polynomial. This is
formal polynomial substitution, which preserves the next round polynomial
even over fields where agreement as functions would be insufficient.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open MvPolynomial

variable {F : Type} [FiniteField F] {n : ℕ}

/-- Table interpolation by successive affine folds agrees with the multilinear
extension used by the claim at every field point. -/
theorem Column.evalMle_eq (v : Column F n) (x : Fin n → F) :
    CompPoly.CMlPolynomialEval.evalMle v (Vector.ofFn x) = eval x (extension v) := by
  rw [CompPoly.CMlPolynomialEval.eval_mle_eq_eval, extension,
    ← CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE']
  simp only [Fin.getElem_fin, Vector.ofFn_getElem]

/-- Evaluate the summand at the final point directly from the authenticated
columns and the prover's fixed helper. -/
def Claim.evaluate (q : Claim F n) (x : Fin n → F) : F :=
  let point := Vector.ofFn x
  let z := q.batch ∘ Fin.succ
  let e := ∏ i : Fin n, (z i * x i + (1 - z i) * (1 - x i))
  combine (CompPoly.CMlPolynomialEval.evalMleFold q.columns.denominator point)
    (CompPoly.CMlPolynomialEval.evalMleFold q.columns.weight point)
    (CompPoly.CMlPolynomialEval.evalMleFold q.auxiliary point) (q.batch 0 * e)

/-- Evaluation uses the full summand, including its equality factor. -/
theorem Claim.evaluate_eq (q : Claim F n) (x : Fin n → F) :
    q.evaluate x = eval x q.summand := by
  simp only [evaluate, CompPoly.CMlPolynomialEval.evalMleFold_eq_evalMle, Column.evalMle_eq,
    ← eqTilde_eq_prod, eqTilde, summand, combine,
    map_add, map_mul, map_sub, map_pow, eval_C]

/-- Fold one prover layer. The scalar absorbs the fixed coordinate of the
equality polynomial, while the other coordinates shift down by one. -/
def Claim.fold (q : Claim F (n + 1)) (r : F) : Claim F n :=
  let y := q.batch (Fin.succ 0)
  let b := q.batch 0 * ((1 - y) * (1 - r) + y * r)
  -- Materialize the shifted coordinates. Otherwise the next equality
  -- table repeatedly traverses the previous rounds' function closures.
  let tail := Vector.ofFn (q.batch ∘ Fin.succ ∘ Fin.succ : Fin n → F)
  { columns := ⟨CompPoly.CMlPolynomialEval.evalMleLayer q.columns.denominator r,
                CompPoly.CMlPolynomialEval.evalMleLayer q.columns.weight r⟩
    auxiliary := CompPoly.CMlPolynomialEval.evalMleLayer q.auxiliary r
    batch := Fin.cons b tail.get }

/-- Evaluating a folded column fixes the first coordinate of its extension. -/
theorem Column.eval_fold (v : Column F (n + 1)) (r : F) (x : Fin n → F) :
    eval x (extension (CompPoly.CMlPolynomialEval.evalMleLayer v r)) =
      eval (Fin.cons r x) (extension v) := by
  rw [← Column.evalMle_eq, ← Column.evalMle_eq, CompPoly.CMlPolynomialEval.evalMle_succ]
  have head : (Vector.ofFn (Fin.cons r x : Fin (n + 1) → F)).head = r := by
    change (Vector.ofFn (Fin.cons r x : Fin (n + 1) → F))[0] = r
    simp
  have tail : (Vector.ofFn (Fin.cons r x : Fin (n + 1) → F)).tail = Vector.ofFn x := by
    ext j hj
    simp [Vector.tail_eq_cast_extract, Nat.add_comm]
    exact Fin.cons_succ (α := fun _ : Fin (n + 1) => F) r x ⟨j, hj⟩
  rw [head, tail]

private theorem extension_fold (v : Column F (n + 1)) (r : F) :
    extension (CompPoly.CMlPolynomialEval.evalMleLayer v r) =
      aeval (Fin.cons (C r) X : Fin (n + 1) → MvPolynomial (Fin n) F) (extension v) := by
  let i : Fin (n + 1 + 1) := ⟨1, by omega⟩
  have hsub : fixFirstVariablesSubst (ℓ := n + 1) i (fun _ => r) =
      (Fin.cons (C r) X : Fin (n + 1) → MvPolynomial (Fin n) F) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp [fixFirstVariablesSubst, i]
      rfl
  rw [← hsub, ← fixFirstVariablesOfMQP_eq_aeval]
  apply eq_of_degreeOf_le_one_of_eval_zeroOne_eq
  · exact MLE_degreeOf _
  · exact (mem_restrictDegree_iff_degreeOf_le _ _).mp
      (fixFirstVariablesOfMQP_degreeLE (n + 1) i (MLE_mem_restrictDegree _))
  · intro x
    rw [Column.eval_fold]
    exact (eval_fixFirstVariablesOfMQP_cons r (extension v) x).symm

/-- Fixing the first variable of the formal polynomial gives exactly the
polynomial represented by the next dense layer. -/
theorem Claim.summand_fold (q : Claim F (n + 1)) (r : F) :
    (q.fold r).summand =
      aeval (Fin.cons (C r) X : Fin (n + 1) → MvPolynomial (Fin n) F) q.summand := by
  simp only [summand, fold, extension_fold, combine, map_add, map_mul, map_sub, map_pow,
    aeval_C, algebraMap_eq, Fin.cons_zero]
  congr 2
  rw [eqPolynomial_expanded, eqPolynomial_expanded, Fin.prod_univ_succ]
  simp only [Function.comp_apply, Fin.cons_succ, Vector.get_eq_getElem, Vector.getElem_ofFn,
    map_prod, map_add, map_mul,
    map_sub, map_one, aeval_C, algebraMap_eq, aeval_X, Fin.cons_zero]
  ring

/-- The value of a folded claim at the remaining variables is the original
value with the verifier's challenge prepended. -/
theorem Claim.eval_fold (q : Claim F (n + 1)) (r : F) (x : Fin n → F) :
    eval x (q.fold r).summand = eval (Fin.cons r x) q.summand := by
  rw [summand_fold]
  change eval₂Hom (RingHom.id F) x _ = _
  rw [map_aeval, algebraMap_eq, eval₂Hom_comp_C]
  refine congrArg (fun f => eval₂Hom (RingHom.id F) f q.summand) (funext fun j => ?_)
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp

end CleanArkLib.LogUp
