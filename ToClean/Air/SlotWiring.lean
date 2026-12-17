module

public import ToClean.Air.TableSlots

/-! # Transferring a row predicate to a fixed slot array

A component with a privately determined physical height may have arbitrary
free columns after its verifier-owned prefix. To install its fixed cells on
a public array, it suffices to certify the occupancy mask and to recover the
predicate at each occupied index. This does not require the certificate or
the free columns to be unique.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.TableSlots

variable {F A : Type} [FiniteField F] {width m : Nat}

/-- Occupancy gates every row check, including those on the table's own padding. -/
def Wired (flags : Vector F m) (rows : List (Array F))
    (check : Fin m → Option (Array F) → Prop) : Prop :=
  ∀ i : Fin m, flags[i.val] ≠ 0 → check i rows[i.val]?

/-- Characterize exactly the visible rows, leaving unoccupied slots arbitrary. -/
theorem wired_iff (input : Input width m F) (mask : (Gadgets.PrefixMask.circuit m).Spec input.1)
    (h : Nat) (valid : A → Prop) (wire : A → Fin m → Option (Array F) → Prop)
    (physical : Fin h → Option (Array F) → Prop)
    (shape : (∃ a, valid a) ↔ h ≤ m ∧ ∀ i : Fin m, input.1[i.val] = if i.val < h then 1 else 0)
    (same : ∀ a, valid a → ∀ (i : Fin m) (hi : i.val < h) r, wire a i r ↔ physical ⟨i.val, hi⟩ r) :
    (∃ a, valid a ∧ Wired input.1 (input.2.toList.map Vector.toArray) (wire a)) ↔
      (opened input).length = h ∧ ∀ i : Fin h, physical i ((opened input).map Vector.toArray)[i.val]? := by
  constructor
  · rintro ⟨a, ok, cells⟩
    obtain ⟨fit, tags⟩ := shape.mp ⟨a, ok⟩
    rw [opened, height_eq input fit tags, List.map_take]
    refine ⟨by simp [fit], ?_⟩
    intro i
    let j : Fin m := ⟨i.val, i.isLt.trans_le fit⟩
    have on : input.1[j.val] ≠ 0 := by rw [tags j, ite_eq_left i.isLt]; exact one_ne_zero
    rw [List.getElem?_take, ite_eq_left i.isLt]
    exact (same a ok j i.isLt _).mp (cells j on)
  · rintro ⟨length, cells⟩
    obtain ⟨k, fit, tags⟩ := mask
    have eq : k = h := by simpa [opened, height_eq input fit tags, fit] using length
    subst k
    obtain ⟨a, ok⟩ := shape.mpr ⟨fit, tags⟩
    refine ⟨a, ok, ?_⟩
    intro i live
    have hi : i.val < h := by
      by_contra absent
      exact live ((tags i).trans (ite_eq_right absent))
    have cell := cells ⟨i.val, hi⟩
    rw [opened, height_eq input fit tags, List.map_take, List.getElem?_take, ite_eq_left hi] at cell
    exact (same a ok i hi _).mpr cell

end Clean.Air.Flat.TableSlots
