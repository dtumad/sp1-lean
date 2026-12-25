module

public import ToClean.Air.BalancePolynomial
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # A weighted LogUp claim with perfect completeness at poles

The verifier maps a fixed Clean ledger to denominators `d` and signed weights `w`.
An honest prover supplies one auxiliary column `u = w / d²`. The sum to check
is the sum of `d * u`. The pointwise relation is `d * (d² * u - w) = 0`.
For a zero denominator both terms vanish for every choice of auxiliary value.
A balanced ledger therefore has an honest opening for every challenge, even
when several distinct keys have the same denominator.

Two polynomials control soundness. The first excludes poles and roots of the
original balance numerator with a single degree bound. Once the prover fixes
the whole auxiliary column, a second random vector batches the sum and the
pointwise relations into one claim of individual degree at most five.
-/

@[expose] public section

namespace CleanArkLib.LogUp
open Clean.Air.Flat.LogUpCircuit Clean.Air.Flat.LogUpCircuit.Fingerprint
open Finset MvPolynomial

variable {F : Type} [FiniteField F] {w k n : ℕ}

/-- One Boolean hypercube of field elements, indexed in ArkLib's `MLE'` order. -/
abbrev Column (F : Type) (n : ℕ) := Vector F (2 ^ n)

/-- Columns computed by the verifier from a fixed ledger and its first challenge. -/
structure Columns (F : Type) (n : ℕ) where
  denominator : Column F n
  weight : Column F n

/-- Extend a vector to the cube with a specified default, preserving its prefix. -/
def Column.pad (room : k ≤ 2 ^ n) (v : Vector F k) (a : F) : Column F n :=
  Vector.cast (Nat.add_sub_of_le room) (v ++ Vector.replicate (2 ^ n - k) a)

/-- Keep each physical interaction once. Extra Boolean points have denominator
one and weight zero. The public capacity proof rules out truncation. -/
def columns (room : k ≤ 2 ^ n) (x : Input w k F) (r : Fin (w + 1) → F) : Columns F n :=
  ⟨Column.pad room (Vector.ofFn fun i : Fin k => linear r x.1[i]) 1, Column.pad room x.2 0⟩

/-- Every denominator on the ledger is Clean's full tuple fingerprint. -/
theorem denominator_cast (room : k ≤ 2 ^ n) (x : Input w k F) (r) (i : Fin k) :
    (columns room x r).denominator[i.castLE room] = linear r x.1[i] := by
  simp [columns, Column.pad, Vector.getElem_append_left i.isLt]

/-- The weight at each physical position includes its original sign. -/
theorem weight_cast (room : k ≤ 2 ^ n) (x : Input w k F) (r) (i : Fin k) :
    (columns room x r).weight[i.castLE room] = x.2[i] := by
  simp [columns, Column.pad, Vector.getElem_append_left i.isLt]

/-- The padding values are independent of the opening and both challenges. -/
theorem padding (room : k ≤ 2 ^ n) (x : Input w k F) (r) (i : Fin (2 ^ n)) (hi : k ≤ i) :
    (columns room x r).denominator[i] = 1 ∧ (columns room x r).weight[i] = 0 := by
  simp [columns, Column.pad, Vector.getElem_append, Nat.not_lt.mpr hi]

/-- The auxiliary column is fixed after the tuple challenge and before batching. -/
def Columns.honest (c : Columns F n) : Column F n :=
  Vector.ofFn fun i => c.weight[i] / c.denominator[i] ^ 2

/-- The gated residual vanishes at every pole without a constraint on the helper. -/
def Columns.residual (c : Columns F n) (u : Column F n) (i : Fin (2 ^ n)) : F :=
  c.denominator[i] * (c.denominator[i] ^ 2 * u[i] - c.weight[i])

/-- The value to sum over all padded entries. -/
def Columns.mass (c : Columns F n) (u : Column F n) : F :=
  ∑ i : Fin (2 ^ n), c.denominator[i] * u[i]

/-- Honest quotient witnesses satisfy the gated relation on the entire cube. -/
theorem Columns.residual_honest (c : Columns F n) (i : Fin (2 ^ n)) :
    c.residual c.honest i = 0 := by
  by_cases hd : c.denominator[i.val] = 0
  · simp [residual, hd]
  · simp [residual, honest, mul_div_cancel₀ _ (pow_ne_zero 2 hd)]

private theorem quotient (d w : F) :
    d * (w / d ^ 2) = w / d := by
  by_cases hd : d = 0
  · simp [hd]
  · field_simp

private theorem sum_quotients {x : Input w k F} (h : Balanced x) (r : Fin (w + 1) → F) :
    (∑ i : Fin k, x.2[i] / linear r x.1[i]) = 0 := by
  let key := fun i : Fin k => x.1[i]
  let keys := univ.image key
  have mem (i) (_ : i ∈ univ) : key i ∈ keys := mem_image_of_mem key (mem_univ i)
  rw [← sum_fiberwise_of_maps_to mem]
  apply sum_eq_zero
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  trans (∑ j : Fin k with key j = key i, x.2[j]) / linear r (key i)
  · simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun j hj => congrArg (fun v => x.2[j] * v⁻¹) (congrArg (linear r) (mem_filter.mp hj).2)
  · rw [sum_filter, show (∑ j : Fin k, if key j = key i then x.2[j] else 0) = 0 from h i,
      zero_div]

private theorem sum_padded (room : k ≤ 2 ^ n) (x : Input w k F) (r) :
    let c := columns room x r
    (∑ i : Fin (2 ^ n), c.weight[i] / c.denominator[i]) =
      ∑ i : Fin k, x.2[i] / linear r x.1[i] := by
  dsimp only
  symm
  apply Fintype.sum_of_injective (Fin.castLE room) (Fin.castLEEmb room).injective
  · intro i hi
    have out : k ≤ i := Nat.le_of_not_gt fun h => hi ⟨⟨i, h⟩, rfl⟩
    rw [(padding room x r i out).2, zero_div]
  · intro i
    rw [weight_cast, denominator_cast]

/-- The honest sum on the padded cube is precisely the original signed
quotient sum. Lean's division at zero drops the terms at poles. -/
theorem mass_honest_eq_sum (room : k ≤ 2 ^ n) (x : Input w k F) (r) :
    let c := columns room x r
    c.mass c.honest = ∑ i : Fin k, x.2[i] / linear r x.1[i] := by
  simpa [Columns.mass, Columns.honest, quotient] using sum_padded room x r

/-- No nonzero-denominator premise is needed for completeness. -/
theorem mass_honest (room : k ≤ 2 ^ n) {x : Input w k F} (h : Balanced x) (r) :
    let c := columns room x r
    c.mass c.honest = 0 :=
  (mass_honest_eq_sum room x r).trans (sum_quotients h r)

/-- One bad event covers both poles and zeros of the balance numerator.
Padding factors are identically one, so only the physical slots enter. -/
noncomputable def exceptional (x : Input w k F) : MvPolynomial (Fin (w + 1)) F :=
  polynomial x * ∏ i : Fin k, factor x.1[i]

/-- An unbalanced ledger always gives a nonzero exceptional polynomial. -/
theorem exceptional_ne_zero {x : Input w k F} (bad : ¬ Balanced x) : exceptional x ≠ 0 :=
  mul_ne_zero (mt (polynomial_eq_zero_iff x).mp bad)
    (prod_ne_zero_iff.mpr fun _ _ => factor_ne _)

/-- Product degree, with the numerator and the pole factors counted separately. -/
theorem degree_exceptional (x : Input w k F) :
    (exceptional x).totalDegree ≤ k - 1 + k := by
  apply (totalDegree_mul ..).trans
  refine Nat.add_le_add (degree_polynomial x) ?_
  refine (totalDegree_finsetProd ..).trans ((sum_le_sum fun j _ => degree_factor _).trans ?_)
  simp

private theorem mass_quotient (c : Columns F n) (u : Column F n)
    (nonzero : ∀ i : Fin (2 ^ n), c.denominator[i] ≠ 0) (correct : ∀ i, c.residual u i = 0) :
    c.mass u = ∑ i : Fin (2 ^ n), c.weight[i] / c.denominator[i] := by
  apply sum_congr rfl
  intro i _
  have h := (mul_eq_zero.mp (correct i)).resolve_left (nonzero i)
  rw [eq_div_iff (nonzero i), mul_right_comm, ← pow_two]
  exact sub_eq_zero.mp h

private theorem numerator_eval (x : Input w k F) (r)
    (nonzero : ∀ i : Fin k, linear r x.1[i] ≠ 0) :
    eval r (polynomial x) = (∑ i : Fin k, x.2[i] / linear r x.1[i]) *
        ∏ i : Fin k, linear r x.1[i] := by
  simp only [polynomial, numerator, map_sum, map_mul, map_prod, eval_C, eval_factor, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase univ (fun j : Fin k => linear r x.1[j]) hi, ← mul_assoc,
    div_mul_cancel₀ _ (nonzero i)]

/-- If all pointwise relations and the mass check hold, the first challenge
is exceptional. This implication applies to arbitrary auxiliary columns. -/
theorem exceptional_of_checks (room : k ≤ 2 ^ n) (x : Input w k F) (r)
    (u : Column F n) (mass : (columns room x r).mass u = 0)
    (correct : ∀ i, (columns room x r).residual u i = 0) :
    eval r (exceptional x) = 0 := by
  simp only [exceptional, map_mul, map_prod, eval_factor]
  by_cases h : (∏ i : Fin k, linear r x.1[i]) = 0
  · rw [h, mul_zero]
  have real (i : Fin k) : linear r x.1[i] ≠ 0 := prod_ne_zero_iff.mp h i (mem_univ i)
  have allNonzero (i : Fin (2 ^ n)) : (columns room x r).denominator[i] ≠ 0 := by
    by_cases hi : i.val < k
    · exact (denominator_cast room x r ⟨i, hi⟩).symm ▸ real ⟨i, hi⟩
    · rw [(padding room x r i (Nat.le_of_not_gt hi)).1]
      exact one_ne_zero
  rw [mass_quotient _ _ allNonzero correct, sum_padded] at mass
  rw [numerator_eval x r real, mass, zero_mul, zero_mul]

end CleanArkLib.LogUp
