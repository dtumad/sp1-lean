module

public import Clean.Gadgets.Boolean
public import Clean.Circuit.Loops

/-! # Private initial segments of a public slot budget

The Boolean activity vector encodes exactly one prefix. Its length remains a
private witness, including the empty and fully occupied cases.
-/

@[expose] public section

open Clean

namespace Gadgets.PrefixMask
open Circuit
variable {F : Type} [FiniteField F]

/-- Boolean slots with no zero-to-one transition are occupied on an initial segment. -/
theorem of_constraints {n : ℕ} (mask : Fin n → F)
    (hbool : ∀ i, IsBool (mask i))
    (hstep : ∀ i : Fin (n - 1),
      mask ⟨i.val + 1, by omega⟩ * (1 - mask ⟨i.val, by omega⟩) = 0) :
    ∃ k ≤ n, ∀ i, mask i = if i.val < k then 1 else 0 := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases hbool 0 with hzero | hone
    · refine ⟨0, Nat.zero_le _, ?_⟩
      intro i
      suffices ∀ j (hj : j < n + 1), mask ⟨j, hj⟩ = 0 by simpa using this i.val i.isLt
      intro j
      induction j with
      | zero => intro _; exact hzero
      | succ j hj =>
        intro hbound
        have hs := hstep ⟨j, by omega⟩
        simpa [hj (by omega)] using hs
    · obtain ⟨k, hk, hmask⟩ := ih (fun i => mask i.succ) (fun i => hbool i.succ)
        (fun i => hstep ⟨i.val + 1, by omega⟩)
      refine ⟨k + 1, by omega, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hone
      · simpa using hmask j

/-- Natural length of the occupied prefix of a valid mask. -/
def length {n : Nat} (mask : Vector F n) : Nat := mask.toList.countP (· == 1)

/-- The list representation used in row recurrences. -/
theorem prefix_eq {m : Nat} (mask : Vector F m) {k : Nat} (hk : k ≤ m)
    (entries : ∀ i : Fin m, mask[i.val] = if i.val < k then 1 else 0) :
    mask.toList = List.replicate k 1 ++ List.replicate (m - k) 0 := by
  apply List.ext_getElem
  · simp [hk]
  · intro i left right
    have inside : i < m := by simpa using left
    have mi : mask[i] = if i < k then 1 else 0 := entries ⟨i, inside⟩
    rw [Vector.getElem_toList, mi, List.getElem_append]
    by_cases h : i < k <;> simp [h]

/-- Count the occupied entries as a natural number, independently of the field characteristic. -/
theorem count_eq {capacity k : Nat} (mask : Vector F capacity) (hk : k ≤ capacity)
    (entries : ∀ i : Fin capacity, mask[i] = if i.val < k then 1 else 0) :
    length mask = k := by
  simp [length, prefix_eq mask hk entries, List.countP_replicate]

/-- A private length bounded by the public number of slots. -/
def circuit (n : Nat) : FormalAssertion F (fields n) where
  main mask := do
    Circuit.forEach mask fun b => assertZero (b * (b - 1))
    Circuit.forEach (Vector.ofFn fun i : Fin (n - 1) =>
      mask[i.val + 1] * (1 - mask[i.val])) assertZero
  Spec mask := ∃ k ≤ n, ∀ i : Fin n, mask[i] = if i.val < k then 1 else 0
  soundness := by
    circuit_proof_start
    subst input
    obtain ⟨flags, steps⟩ := h_holds
    apply of_constraints
    · intro i
      simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields, IsBool.iff_mul_sub_one] using flags i
    · intro i
      simpa only [circuit_norm, ProvableType.Clean.getElem_eval_fields] using steps i
  completeness := by
    circuit_proof_start
    subst input
    obtain ⟨k, hk, maskAt⟩ := h_spec
    constructor
    · intro i
      rw [maskAt i]
      split <;> simp
    · intro i
      have here := maskAt ⟨i.val, by omega⟩
      have after := maskAt ⟨i.val + 1, by omega⟩
      simp only [circuit_norm] at here after ⊢
      rw [here, after]
      split <;> split <;> simp_all
      omega

end Gadgets.PrefixMask
