module

public import ToClean.Air.StaticMembershipCells
public import ToClean.Air.TableSlots

/-! # Wiring fixed providers at a public capacity

Clean distinguishes membership and payload channels. Both expose the same
physical inputs. This adapter identifies the exact occupied prefix of a
masked array with those inputs, including duplicate and padding rows.
-/

@[expose] public section

open Clean

namespace Clean.StaticTable
open Air.Flat Circuit

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] {m : Nat}

/-- The channel and its routing change which messages are sent. The width,
height and fixed cells coincide with membership, leaving one count per row. -/
theorem payload_fits_iff (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (rows : List (Array F)) :
    WitnessGeneration.Fits (t.payloadComponent ch valid bound) rows ↔
      ∃ counts : Vector F t.height, rows = t.payloadCells counts.toList := by
  exact t.membership_fits_iff bound rows

/-- Every occupied slot contains the complete tagged entry and its count.
Only the slot mask gates the equality, even when demand is zero. -/
def Wired (flags : Vector F m) (entry : Fin m → Entry Row F)
    (counts : Vector F m) (rows : List (Array F)) : Prop :=
  ∀ i : Fin m, flags[i.val] ≠ 0 → rows[i.val]? =
    some (toElements (M := ProvablePair (Entry Row) field) (entry i, counts[i.val])).toArray

/-- A fixed array implements the wiring with one masked equality per cell. -/
theorem wired_iff_zero (flags : Vector F m) (entry : Fin m → Entry Row F)
    (counts : Vector F m) (rows : Vector (Vector F (size (ProvablePair (Entry Row) field))) m) :
    Wired flags entry counts (rows.toList.map Vector.toArray) ↔
      ∀ i : Fin m, ∀ j : Fin (size (ProvablePair (Entry Row) field)),
        flags[i.val] * (rows[i.val][j.val] -
          (toElements (M := ProvablePair (Entry Row) field) (entry i, counts[i.val]))[j.val]) = 0 := by
  apply forall_congr'
  intro i
  rw [List.getElem?_eq_getElem (by simp), List.getElem_map,
    Vector.getElem_toList, Option.some.injEq, Vector.toArray_inj]
  by_cases off : flags[i.val] = 0
  · simp [off]
  simp only [off, ne_eq, not_false_eq_true, forall_const, mul_eq_zero, false_or, sub_eq_zero]
  exact ⟨fun eq j => congrArg (fun v : Vector F (size (ProvablePair (Entry Row) field)) => v[j.val]) eq,
    fun eq => Vector.ext fun j h => eq ⟨j, h⟩⟩

/-- A prefix mask and the fixed entries on its occupied slots recover exactly
the provider's submitted table. Unused capacity places no condition on the suffix. -/
theorem wired_iff (t : StaticTable F Row) (flags : Vector F m) (entry : Fin m → Entry Row F)
    (room : t.height ≤ m)
    (mask : ∀ i : Fin m, flags[i.val] = if i.val < t.height then 1 else 0)
    (at_index : ∀ i : Fin m, i.val < t.height → entry i = t.fixedEntry i.val)
    (rows : List (Array F)) (full : rows.length = m) :
    (∃ counts, Wired flags entry counts rows) ↔
      ∃ counts : Vector F t.height, rows.take t.height = t.payloadCells counts.toList := by
  constructor
  · rintro ⟨cs, wired⟩
    refine ⟨Vector.ofFn fun i => cs[i.val]'(i.isLt.trans_le room), ?_⟩
    apply List.ext_getElem
    · simp [payloadCells, full, room]
    · intro j h _
      have lt : j < t.height := h.trans_le (List.length_take_le _ _)
      let i : Fin m := ⟨j, lt.trans_le room⟩
      have atCell := wired i (by rw [mask, ite_eq_left lt]; exact one_ne_zero)
      rw [List.getElem?_eq_getElem (by rw [full]; exact i.isLt), Option.some.injEq,
        at_index i lt] at atCell
      simp only [List.getElem_take, payloadCells, List.getElem_mapIdx, Vector.getElem_toList,
        Vector.getElem_ofFn]
      exact atCell
  · rintro ⟨cs, physical⟩
    refine ⟨Vector.ofFn (fun i : Fin m => if h : i.val < t.height then cs[i.val] else 0), ?_⟩
    intro i live
    have lt : i.val < t.height := by
      by_contra h
      exact live ((mask i).trans (ite_eq_right h))
    have same := congrArg (fun rows : List (Array F) => rows[i.val]?) physical
    rw [List.getElem?_eq_getElem (by simp [full, lt, i.isLt]), List.getElem_take,
      List.getElem?_eq_getElem (by simp [payloadCells, lt])] at same
    rw [Vector.getElem_ofFn, dite_eq_left lt, at_index i lt,
      List.getElem?_eq_getElem (by rw [full]; exact i.isLt)]
    simpa only [payloadCells, List.getElem_mapIdx, Vector.getElem_toList] using same

/-- Replace any fixed provider by a certificate for its entries and physical
height. The proof of `shape` treats unused space independently of the visible
rows. It must also construct the certificate, even at zero demand. -/
theorem wired_opened_iff (t : StaticTable F Row) {width : Nat}
    (input : TableSlots.Input width m F) (mask : (Gadgets.PrefixMask.circuit m).Spec input.1)
    {α : Type} (valid : α → Prop) (entry : α → Fin m → Entry Row F)
    (shape : (∃ a, valid a) ↔ t.height ≤ m ∧
      ∀ i : Fin m, input.1[i.val] = if i.val < t.height then 1 else 0)
    (cells : ∀ a, valid a → ∀ i : Fin m, i.val < t.height → entry a i = t.fixedEntry i.val) :
    (∃ a counts, valid a ∧ Wired input.1 (entry a) counts (input.2.toList.map Vector.toArray)) ↔
      ∃ counts : Vector F t.height,
        (TableSlots.opened input).map Vector.toArray = t.payloadCells counts.toList := by
  have full : (input.2.toList.map Vector.toArray).length = m := by simp
  rw [TableSlots.opened, List.map_take]
  constructor
  · rintro ⟨a, cs, ok, rows⟩
    obtain ⟨fit, flags⟩ := shape.mp ⟨a, ok⟩
    rw [TableSlots.height_eq input fit flags]
    exact (t.wired_iff _ _ fit flags (cells a ok) _ full).mp ⟨cs, rows⟩
  · rintro ⟨cs, rows⟩
    obtain ⟨k, fit, flags⟩ := mask
    rw [TableSlots.height_eq input fit flags] at rows
    have eq : k = t.height := by
      simpa [full, fit, payloadCells] using congrArg List.length rows
    subst k
    obtain ⟨a, ok⟩ := shape.mpr ⟨fit, flags⟩
    obtain ⟨cs', wired⟩ := (t.wired_iff _ _ fit flags (cells a ok) _ full).mpr ⟨cs, rows⟩
    exact ⟨a, cs', ok, wired⟩

end Clean.StaticTable
