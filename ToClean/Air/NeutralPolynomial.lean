/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.BalancePolynomial

/-! # A fixed-length balance check with implicit factors for disabled sites

Each disabled occurrence retains its place and signed weight, which must be zero.
Replacing its factor by one preserves the formal identity and makes the degree
depend only on the enabled positions. The enabled set must be fixed before the
challenge. Natural occurrence guards still count every occupied site.
-/

@[expose] public section

namespace Clean.Air.Flat.LogUpCircuit.Fingerprint.Neutral
open Finset MvPolynomial

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Retaining an unused occurrence multiplies the numerator by its factor. -/
theorem dormant (s : Finset ι) (d w : ι → R) (zero : ∀ i ∉ s, w i = 0) :
    numerator univ d w = (∏ j ∈ univ \ s, d j) * numerator s d w := by
  unfold numerator
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [zero i hi, zero_mul]), mul_sum]
  apply sum_congr rfl
  intro i hi
  have sub := erase_subset_erase i (subset_univ s)
  have diff : (univ.erase i) \ s.erase i = univ \ s := by
    ext j
    by_cases e : j = i
    · simp [e, hi]
    · simp [e]
  rw [← prod_sdiff sub, diff, mul_left_comm]

/-- A unit factor contributes nothing to the degree or the residual numerator. -/
theorem neutral (s : Finset ι) (d w : ι → R) (zero : ∀ i ∉ s, w i = 0) :
    numerator univ (fun i => if i ∈ s then d i else 1) w = numerator s d w := by
  rw [dormant s _ _ zero, prod_eq_one (fun j hj => ite_eq_right (mem_sdiff.mp hj).2), one_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  exact prod_congr rfl (fun j hj => ite_eq_left (mem_of_mem_erase hj))

variable {F : Type} [FiniteField F] {w n : Nat}
variable (x : Input w n F) (s : Finset (Fin n)) (e : Fin n → F)

/-- The formal polynomial on the selected sites. -/
noncomputable def kept : MvPolynomial (Fin (w+1)) F :=
  numerator s (fun i => factor x.1[i]) (fun i => C x.2[i])

theorem kept_iff (off : ∀ i ∉ s, x.2[i] = 0) : kept x s = 0 ↔ Balanced x := by
  rw [← polynomial_eq_zero_iff, polynomial, dormant s _ _ (fun i hi => by rw [off i hi, map_zero])]
  have h : (∏ j ∈ univ \ s, factor x.1[j]) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => factor_ne _
  exact (mul_eq_zero_iff_left h).symm

theorem degree : (kept x s).totalDegree ≤ s.card - 1 :=
  degree_numerator x s

/-- Same loop length as the original check. Only the factor changes. -/
def scan (r : Fin (w+1) → F) : F :=
  (Fin.foldl n (fun a i => step a (1 + e i * (linear r x.1[i] - 1)) x.2[i]) (0,1)).1

theorem scan_eval (bits : ∀ i, e i = if i ∈ s then 1 else 0)
    (off : ∀ i ∉ s, x.2[i] = 0) (r : Fin (w+1) → F) :
    scan x e r = eval r (kept x s) := by
  have gated (i : Fin n) : 1 + e i * (linear r x.1[i] - 1) = if i ∈ s then linear r x.1[i] else 1 := by
    by_cases hi : i ∈ s <;> simp [bits, hi]
  rw [scan, Fin.foldl_eq_finRange_foldl, fold_eq _ (List.nodup_finRange _)]
  simp only [List.toFinset_finRange, gated]
  rw [neutral s _ _ off]
  simp [kept, numerator, eval_factor]

theorem complete (bits : ∀ i, e i = if i ∈ s then 1 else 0)
    (off : ∀ i ∉ s, x.2[i] = 0) (balanced : Balanced x) (r : Fin (w+1) → F) :
    scan x e r = 0 := by
  rw [scan_eval x s e bits off, (kept_iff x s off).mpr balanced, map_zero]

/-- Enabled exactly at nonzero weight, independently of the challenge. -/
def enable (i : Fin n) : F := 1 - (if x.2[i] = 0 then 1 else 0)

/-- Positions with a nonzero signed multiplicity in the original ledger. -/
def active : Finset (Fin n) := univ.filter (fun i => x.2[i] ≠ 0)

theorem enabled (i : Fin n) : enable x i = if i ∈ active x then 1 else 0 := by
  by_cases hi : x.2[i.val] = 0 <;> simp [enable, active, hi]

theorem disabled (i : Fin n) (hi : i ∉ active x) : x.2[i] = 0 := by
  simpa [active] using hi

/-- A single unused factor can introduce a root. The masked check rejects this
unbalanced example at every challenge. -/
theorem one_disabled (K : Type) [FiniteField K] :
    ∃ y : Input 0 2 K, ¬ Balanced y ∧ check y (fun _ => 0) = 0 ∧
      ∀ r, scan y (enable y) r = 1 := by
  let y : Input 0 2 K := (Vector.replicate 2 #v[], #v[1, 0])
  have masked (r) : scan y (enable y) r = 1 := by
    simp [scan, Fin.foldl_eq_finRange_foldl, List.finRange_succ, step, enable, y, linear]
  refine ⟨y, fun good => ?_, ?_, masked⟩
  · exact one_ne_zero ((masked (fun _ => 0)).symm.trans
      (complete y _ _ (enabled y) (disabled y) good _))
  · simp [check, Fin.foldl_eq_finRange_foldl, List.finRange_succ, step, y, linear]

end Clean.Air.Flat.LogUpCircuit.Fingerprint.Neutral
