module

public import CleanArkLib.LogUp.Algebra
public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.Data.MvPolynomial.Degrees

/-! # Reducing a weighted ledger to a Boolean Sumcheck claim

The prover fixes the auxiliary column `u` after the ledger's tuple challenge.
A fresh vector contains the batching scalar in coordinate zero and the point
of the equality polynomial in its tail. The resulting summand uses only
multilinear extensions of the two derived columns and the fixed helper.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Clean.Air.Flat.LogUpCircuit
open Finset MvPolynomial

variable {F : Type} [FiniteField F] {w k n : ℕ}

/-- Combine the quotient sum and the gated residual. Here `e` already includes
the independent batching scalar multiplying the equality polynomial. -/
def combine {R : Type} [CommRing R] (d w u e : R) : R :=
  d * u + e * (d * (d ^ 2 * u - w))

/-- A Boolean sum claim. Its columns come from the authenticated ledger, its
auxiliary table is a prover message, and its batch vector is chosen last. -/
structure Claim (F : Type) (n : ℕ) where
  columns : Columns F n
  auxiliary : Column F n
  batch : Fin (n + 1) → F

/-- The field entries of a column define one multilinear polynomial. -/
noncomputable def extension (v : Column F n) : MvPolynomial (Fin n) F :=
  MLE' (fun i => v[i])

/-- The summand of the sole Sumcheck claim. -/
noncomputable def Claim.summand (q : Claim F n) : MvPolynomial (Fin n) F :=
  combine (extension q.columns.denominator) (extension q.columns.weight)
    (extension q.auxiliary) (C (q.batch 0) * eqPolynomial (q.batch ∘ Fin.succ))

/-- The Boolean-grid language at target zero. -/
def Claim.Valid (q : Claim F n) : Prop :=
  (∑ x : Fin n → Fin 2, eval (x : Fin n → F) q.summand) = 0

private theorem degreeOf_combine (d w u e : MvPolynomial (Fin n) F) (i : Fin n)
    (hd : d.degreeOf i ≤ 1) (hw : w.degreeOf i ≤ 1)
    (hu : u.degreeOf i ≤ 1) (he : e.degreeOf i ≤ 1) :
    (combine d w u e).degreeOf i ≤ 5 := by
  have hpow := (degreeOf_pow_le i d 2).trans (Nat.mul_le_mul_left _ hd)
  have hmul := (degreeOf_mul_le i (d ^ 2) u).trans (Nat.add_le_add hpow hu)
  have hsub := (degreeOf_sub_le i (d ^ 2 * u) w).trans (max_le hmul (hw.trans (by decide)))
  have hgate := (degreeOf_mul_le i d (d ^ 2 * u - w)).trans (Nat.add_le_add hd hsub)
  exact (degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add hd hu).trans (by decide)))
    ((degreeOf_mul_le ..).trans (Nat.add_le_add he hgate)))

/-- The individual degree is independent of the tuple width and public capacity. -/
theorem Claim.degreeOf_summand (q : Claim F n) (i : Fin n) : q.summand.degreeOf i ≤ 5 := by
  apply degreeOf_combine
  · exact MLE_degreeOf _ _
  · exact MLE_degreeOf _ _
  · exact MLE_degreeOf _ _
  · simpa using (degreeOf_mul_le i (C (q.batch 0)) (eqPolynomial (q.batch ∘ Fin.succ))).trans
      (Nat.add_le_add (degreeOf_C _ _).le (eqPolynomial_degreeOf _ _))

/-- The batching polynomial in the *second* random vector for fixed columns.
The sum constraint is its constant term in the first variable. -/
noncomputable def Columns.batchPolynomial (c : Columns F n) (u : Column F n) :
    MvPolynomial (Fin (n + 1)) F :=
  C (c.mass u) + X 0 * rename Fin.succ (MLE' (c.residual u))

/-- Each variable of the residual extension is multilinear and its multiplier
is a single fresh variable. -/
theorem Columns.degree_batchPolynomial (c : Columns F n) (u : Column F n) :
    (c.batchPolynomial u).totalDegree ≤ n + 1 := by
  apply (totalDegree_add ..).trans
  refine max_le (by simp) ((totalDegree_mul ..).trans ?_)
  have deg := totalDegree_le_card_of_degreeOf_le_one (MLE' (c.residual u)) (MLE_degreeOf _)
  rw [totalDegree_X, Nat.add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le ..).trans ?_) _
  simpa using deg

/-- The formal identity recovers all pointwise checks as well as the sum.
In particular an adaptive prover has to fix the helper *before* the vector. -/
theorem Columns.batchPolynomial_eq_zero_iff (c : Columns F n) (u : Column F n) :
    c.batchPolynomial u = 0 ↔ c.mass u = 0 ∧ ∀ i, c.residual u i = 0 := by
  constructor
  · intro h
    have mass : c.mass u = 0 := by
      have zero := congrArg (eval (fun _ => (0 : F))) h
      simpa [batchPolynomial] using zero
    refine ⟨mass, fun i => ?_⟩
    let b : Fin n → Fin 2 := finFunctionFinEquiv.symm i
    let a : Fin (n + 1) → F := Fin.cons (1 : F) (b : Fin n → F)
    have htail : (a ∘ Fin.succ) = (b : Fin n → F) := by funext j; simp [a]
    have row := congrArg (eval a) h
    rw [batchPolynomial, map_add, eval_C, mass, zero_add, map_mul, eval_X, eval_rename, htail,
      MLE', MLE_eval_zeroOne] at row
    simpa [a, b] using row
  · rintro ⟨mass, checks⟩
    have zero : MLE' (c.residual u) = 0 := (MLE_eq_zero_iff _).mpr fun _ => checks _
    rw [batchPolynomial, mass, zero, map_zero, map_zero, mul_zero, zero_add]

/-- The Boolean sum is exactly the evaluation of the batching polynomial at
the fresh vector. The equality polynomial groups positions in ArkLib's order. -/
theorem Claim.sum_eq_eval (q : Claim F n) :
    (∑ x : Fin n → Fin 2, eval (x : Fin n → F) q.summand) =
      eval q.batch (q.columns.batchPolynomial q.auxiliary) := by
  simp only [summand, combine, extension, MLE', map_add, map_mul, map_sub, map_pow, eval_C,
    MLE_eval_zeroOne, Function.comp_apply, sum_add_distrib]
  rw [Columns.batchPolynomial, map_add, eval_C, map_mul, eval_X, eval_rename, MLE', MLE_eval, mul_sum]
  congr 1
  · exact finFunctionFinEquiv.sum_comp (fun i => q.columns.denominator[i] * q.auxiliary[i])
  · apply sum_congr rfl
    intro x _
    rw [eqPolynomial_symm, mul_assoc]
    rfl

/-- Outside the first challenge's exceptional set, the second polynomial
cannot vanish identically, even for a malicious auxiliary column. -/
theorem batchPolynomial_ne_zero (room : k ≤ 2 ^ n) (x : Input w k F) (r)
    (good : eval r (exceptional x) ≠ 0) (u : Column F n) :
    (columns room x r).batchPolynomial u ≠ 0 := by
  intro zero
  obtain ⟨mass, checks⟩ := (Columns.batchPolynomial_eq_zero_iff _ _).mp zero
  exact good (exceptional_of_checks room x r u mass checks)

/-- With the canonical helper the batch vector disappears from the sum.
Only the signed quotient sum remains, including zero terms at poles. -/
theorem Columns.sum_honest (c : Columns F n) (a : Fin (n + 1) → F) :
    (∑ x : Fin n → Fin 2, eval (x : Fin n → F) (Claim.mk c c.honest a).summand) =
      c.mass c.honest := by
  have residual : MLE' (c.residual c.honest) = 0 :=
    (MLE_eq_zero_iff _).mpr fun _ => c.residual_honest _
  rw [Claim.sum_eq_eval]
  simp only [batchPolynomial, residual, map_zero, mul_zero, add_zero, eval_C]

/-- Every balanced ledger yields a valid Sumcheck instance for every pair
of random vectors, including the all-zero tuple challenge. -/
theorem honest_valid (room : k ≤ 2 ^ n) {x : Input w k F} (h : Balanced x) (r a) :
    let c := columns room x r
    (Claim.mk c c.honest a).Valid :=
  ((columns room x r).sum_honest a).trans (mass_honest room h r)

end CleanArkLib.LogUp
