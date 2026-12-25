module

public import ToClean.Air.LogUpCircuit
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # A polynomial identity for Clean channel balance

Each occurrence contributes its signed weight divided formally by a linear
factor determined by its full message. Clearing denominators gives a polynomial
of degree at most one less than the ledger length. Its vanishing as a formal
polynomial characterizes exact per-message balance, including repeated keys
and arbitrary field weights.
-/

@[expose] public section

namespace Clean.Air.Flat.LogUpCircuit.Fingerprint
open Finset MvPolynomial

variable {ι K R : Type*} [DecidableEq ι] [DecidableEq K] [CommRing R]

/-- Weighted numerator after clearing the indexed linear factors. -/
def numerator (s : Finset ι) (factor weight : ι → R) : R :=
  ∑ i ∈ s, weight i * ∏ j ∈ s.erase i, factor j

/-- Add one occurrence using the old numerator and denominator. -/
theorem numerator_insert (s : Finset ι) (factor weight : ι → R) {i : ι} (fresh : i ∉ s) :
    numerator (insert i s) factor weight =
      weight i * (∏ j ∈ s, factor j) + factor i * numerator s factor weight := by
  rw [numerator,sum_insert fresh,erase_insert fresh,numerator,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have ne : j ≠ i := ne_of_mem_of_not_mem hj fresh
  rw [erase_insert_of_ne ne.symm,prod_insert (fun h => fresh (mem_of_mem_erase h))]
  ring

private theorem regroup (s : Finset ι) (key : ι → K) (factor : K → R) (weight : ι → R) :
    numerator s (factor ∘ key) weight * (∏ k ∈ s.image key, factor k) =
      numerator (s.image key) factor (fun k => ∑ i ∈ s, if key i = k then weight i else 0) *
        ∏ i ∈ s, factor (key i) := by
  simp only [numerator,sum_mul]
  trans ∑ i ∈ s, weight i * (∏ k ∈ (s.image key).erase (key i), factor k) *
    ∏ j ∈ s, factor (key j)
  · apply sum_congr rfl
    intro i hi
    nth_rw 1 [← mul_prod_erase (s.image key) factor (mem_image_of_mem key hi)]
    nth_rw 1 [← mul_prod_erase s (fun j => factor (key j)) hi]
    simp only [Function.comp_apply]
    ring
  · symm
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp [ite_mul,mem_image_of_mem key hi]

variable {F : Type} [FiniteField F] {width slots : Nat}

/-- Coordinate zero is the pole. Each message coordinate has an independent coefficient. -/
noncomputable def factor (v : Vector F width) : MvPolynomial (Fin (width+1)) F :=
  X 0 - ∑ i : Fin width, C v[i] * X i.succ

/-- The same linear form evaluated at the verifier's challenges. -/
def linear (r : Fin (width+1) → F) (v : Vector F width) : F :=
  r 0 - ∑ i : Fin width, v[i] * r i.succ

/-- Specialize a formal message factor to verifier challenges. -/
theorem eval_factor (r : Fin (width+1) → F) (v : Vector F width) :
    eval r (factor v) = linear r v := by simp [factor,linear]

/-- Even a zero message has a nonzero factor, since the pole has coefficient one. -/
theorem factor_ne (v : Vector F width) : factor v ≠ 0 := by
  intro h
  have e := congrArg (eval (Fin.cons (1 : F) (fun _ : Fin width => 0))) h
  simp [eval_factor,linear] at e

/-- One multivariate polynomial for a fixed ledger. -/
noncomputable def polynomial (x : Input width slots F) : MvPolynomial (Fin (width+1)) F :=
  numerator univ (fun i : Fin slots => factor x.1[i]) (fun i => C x.2[i])

private noncomputable def atKey (v : Vector F width) :
    MvPolynomial (Fin (width+1)) F →+* MvPolynomial (Fin width) F :=
  eval₂Hom C (Fin.cons (∑ i : Fin width, C v[i] * X i) X)

private theorem atKey_factor (v w : Vector F width) :
    atKey v (factor w) = (∑ i : Fin width, C v[i] * X i) - ∑ i : Fin width, C w[i] * X i := by
  simp [atKey,factor]

private theorem atKey_factor_eq_zero (v w : Vector F width) : atKey v (factor w) = 0 ↔ v = w := by
  rw [atKey_factor,sub_eq_zero]
  constructor
  · intro h
    ext j hj
    have same := congrArg (eval (fun i : Fin width => if i = ⟨j,hj⟩ then (1 : F) else 0)) h
    simpa [mul_ite] using same
  · rintro rfl
    rfl

/-- This identity tests the original full-message ledger over the field. It has
perfect completeness even at challenges where some denominators would be zero. -/
theorem polynomial_eq_zero_iff (x : Input width slots F) : polynomial x = 0 ↔ Balanced x := by
  classical
  let key := fun i : Fin slots => x.1[i]
  let weight := fun i : Fin slots => x.2[i]
  let keys := univ.image key
  let total := fun k => ∑ i : Fin slots, if key i = k then weight i else 0
  have groups := regroup univ key factor (fun i => C (σ := Fin (width+1)) (weight i))
  have lift (k : Vector F width) :
      (∑ i : Fin slots, if key i = k then C (σ := Fin (width+1)) (weight i) else 0) = C (total k) := by
    simp [total,apply_ite C]
  simp_rw [lift] at groups
  change polynomial x * (∏ k ∈ keys, factor k) =
    numerator keys factor (fun k => C (total k)) * (∏ i, factor (key i)) at groups
  have left : (∏ k ∈ keys, factor k) ≠ 0 := prod_ne_zero_iff.mpr (fun k _ => factor_ne k)
  have right : (∏ i, factor (key i)) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => factor_ne _)
  constructor
  · intro zero i
    have reduced : numerator keys factor (fun k => C (total k)) = 0 := by
      rw [zero,zero_mul] at groups
      exact (mul_eq_zero.mp groups.symm).resolve_right right
    let k := key i
    have hk : k ∈ keys := mem_image_of_mem key (mem_univ i)
    have specialized := congrArg (atKey k) reduced
    simp only [numerator,map_sum,map_mul,map_prod,map_zero] at specialized
    rw [sum_eq_single_of_mem k hk] at specialized
    · have product : (∏ j ∈ keys.erase k, atKey k (factor j)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j hj => mt (atKey_factor_eq_zero k j).mp (ne_of_mem_erase hj).symm
      have constant := (mul_eq_zero.mp specialized).resolve_right product
      have total_zero : total k = 0 := by simpa [atKey] using constant
      exact total_zero
    · intro j _ different
      have member : k ∈ keys.erase j := mem_erase.mpr ⟨different.symm,hk⟩
      rw [prod_eq_zero member ((atKey_factor_eq_zero k k).mpr rfl),mul_zero]
  · intro balanced
    have all k (hm : k ∈ keys) : total k = 0 := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      exact balanced i
    have reduced : numerator keys factor (fun k => C (total k)) = 0 :=
      sum_eq_zero fun k hk => by simp [all k hk]
    rw [reduced,zero_mul] at groups
    exact (mul_eq_zero.mp groups).resolve_right left

/-- Evaluating a message factor costs at most one degree, regardless of its arity. -/
theorem degree_factor (v : Vector F width) : (factor v).totalDegree ≤ 1 := by
  apply (totalDegree_sub ..).trans
  refine max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_)
  exact (totalDegree_mul ..).trans (by simp)

/-- Only the included factors contribute to the degree of a ledger numerator. -/
theorem degree_numerator (x : Input width slots F) (s : Finset (Fin slots)) :
    (numerator s (fun i => factor x.1[i]) (fun i => C x.2[i])).totalDegree ≤ s.card - 1 := by
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ((sum_le_sum fun j _ => degree_factor _).trans ?_)
  simp [card_erase_of_mem hi]

/-- The error bound depends on the number of physical slots, independently of message arity. -/
theorem degree_polynomial (x : Input width slots F) : (polynomial x).totalDegree ≤ slots - 1 := by
  simpa only [polynomial, card_univ, Fintype.card_fin] using degree_numerator x univ

/-- Evaluate the numerator and denominator together when appending a slot. -/
def step (a : R × R) (d w : R) : R × R := (w * a.2 + d * a.1, d * a.2)

/-- Executable fixed-ledger test. It reads each row once and never divides. -/
def check (x : Input width slots F) (r : Fin (width + 1) → F) : F :=
  (Fin.foldl slots (fun a i => step a (linear r x.1[i]) x.2[i]) (0, 1)).1

/-- The scan accumulates a common numerator and denominator over the visited positions. -/
theorem fold_eq (l : List ι) (unique : l.Nodup) (d w : ι → R) :
    l.foldl (fun a i => step a (d i) (w i)) (0, 1) =
      (numerator l.toFinset d w, ∏ i ∈ l.toFinset, d i) := by
  induction l using List.reverseRecOn with
  | nil => simp [numerator]
  | append_singleton l i ih =>
    have fresh : i ∉ l.toFinset := fun h =>
      (List.nodup_append.mp unique).2.2 i (List.mem_toFinset.mp h) i (by simp) rfl
    rw [List.foldl_append, ih (List.nodup_append.mp unique).1]
    simp [step, numerator_insert, fresh, union_singleton]

/-- The one-pass field computation evaluates the formal numerator. -/
theorem check_eq_eval (x : Input width slots F) (r : Fin (width + 1) → F) :
    check x r = eval r (polynomial x) := by
  rw [check, Fin.foldl_eq_finRange_foldl, fold_eq _ (List.nodup_finRange _)]
  simp [polynomial, numerator, eval_factor]

/-- Every challenge accepts a balanced ledger, even when a linear factor is zero. -/
theorem check_of_balanced {x : Input width slots F} (h : Balanced x) (r) : check x r = 0 := by
  rw [check_eq_eval, (polynomial_eq_zero_iff x).mpr h, map_zero]

/-- Fraction of uniformly sampled challenges accepting a fixed unbalanced ledger.
The prover must fix the ledger before the verifier draws the challenges. -/
theorem false_acceptance_le [Fintype F] {x : Input width slots F} (bad : ¬ Balanced x) :
    #{r : Fin (width + 1) → F | check x r = 0} / ((Fintype.card F : ℚ≥0) ^ (width + 1)) ≤
      (slots - 1 : ℕ) / (Fintype.card F : ℚ≥0) := by
  classical
  have bound := schwartz_zippel_totalDegree (mt (polynomial_eq_zero_iff x).mp bad) (univ : Finset F)
  simp only [Fintype.piFinset_univ, card_univ] at bound
  simpa only [check_eq_eval] using bound.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (degree_polynomial x)) (by positivity))

end Clean.Air.Flat.LogUpCircuit.Fingerprint
