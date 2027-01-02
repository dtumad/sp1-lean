module

public import SP1Clean.Math.Address
public import SP1Clean.Math.SP1Field
public import ToClean.Circuit.EmittedInteraction
public import Clean.Air.Balance
import ToClean.Air.MessageFilter
import Mathlib.Data.List.Sort

/-! # Exact balance of hint positions

The sparse side emits each position once. The dense side emits the negative
marker at every slot, including zeros. Three address limbs distinguish the
positions even when the number of slots exceeds the field characteristic.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootHintBalance
open Circuit

/-- A comparison channel keyed by the complete 48-bit slot index. -/
def channel : Channel SP1Field (fields 3) where
  name := "sp1.boot.hint_positions"
  Guarantees _ _ := True

/-- One signed contribution to the position ledger. -/
def point (weight : SP1Field) (j : Nat) : Interaction SP1Field :=
  channel.pushedIfValue weight (Address.ofNat j)

/-- Every physical slot supplies a negative marker, including inactive slots. -/
def marked {n : Nat} (w : Vector SP1Field n) : List (Interaction SP1Field) :=
  List.ofFn fun i : Fin n => point (-w[i.val]) i.val

private def key (i : Nat) : Array SP1Field := (point 1 i).msg

private theorem key_iff (q : Nat) (hq : q < 2^48) (i : Nat) (hi : i < 2^48) :
    key i = key q ↔ i = q := by
  constructor
  · intro same
    simp only [key, point, Channel.pushedIfValue, Vector.toArray_inj,
      ProvableType.toElements_inj_iff] at same
    have decoded := congrArg Address.toNat same
    rwa [Address.toNat_ofNat _ hi, Address.toNat_ofNat _ hq] at decoded
  · exact congrArg key

-- A message outside the image selects the sentinel just past the largest position.
private theorem query (msg : Array SP1Field) : ∃ q, ∀ i < 2^48, key i = msg ↔ i = q := by
  by_cases hit : ∃ q < 2^48, key q = msg
  · obtain ⟨q, hq, rfl⟩ := hit
    exact ⟨q, key_iff q hq⟩
  · exact ⟨2^48, fun i hi => iff_of_false (fun eq => hit ⟨i, hi, eq⟩) hi.ne⟩

private theorem balance_at (xs : List Nat) (unique : xs.Nodup) (small : ∀ i ∈ xs, i < 2^48)
    (w : Nat → SP1Field) (msg : Array SP1Field) (q : Nat) (selects : ∀ i < 2^48, key i = msg ↔ i = q) :
    balanceOf (xs.map fun i => point (w i) i) msg = if q ∈ xs then w q else 0 := by
  induction xs with
  | nil => simp [balanceOf]
  | cons i xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨hi, tail⟩ := List.forall_mem_cons.mp small
    rw [List.map_cons, balanceOf_cons, ih rest tail]
    have payload : (point (w i) i).msg = key i := rfl
    have weight : (point (w i) i).signedMult = w i := rfl
    rw [payload, weight]
    simp only [selects i hi, List.mem_cons]
    by_cases same : i = q
    · subst q
      simp [fresh]
    · simp [same, Ne.symm same]

private theorem marked_range (n : Nat) (ys : List Nat) :
    marked (Vector.ofFn fun i : Fin n => if i.val ∈ ys then 1 else 0) =
      (List.range n).map fun i => point (-(if i ∈ ys then 1 else 0)) i := by
  apply List.ext_getElem
  · simp [marked]
  · intro i _ _
    simp only [marked, List.getElem_ofFn, Vector.getElem_ofFn, List.getElem_map, List.getElem_range]

/-- Exact balance identifies the increasing list of marked positions. Each key
has at most one occurrence on either side, so only zero and one must differ. -/
theorem marked_iff {n : Nat} (xs ys : List Nat) (left : xs.Pairwise (· < ·))
    (right : ys.Pairwise (· < ·)) (bound : n ≤ 2^48) (small : ∀ i ∈ xs, i < 2^48)
    (fits : ∀ i ∈ ys, i < n) :
    LogUpBalanced (xs.map (point 1) ++
      marked (Vector.ofFn fun i : Fin n => if i.val ∈ ys then 1 else 0)) ↔ xs = ys := by
  have slots : ∀ i ∈ List.range n, i < 2^48 := fun _ h => (List.mem_range.mp h).trans_le bound
  have test (msg : Array SP1Field) (q : Nat) (selects : ∀ i < 2^48, key i = msg ↔ i = q) :
      balanceOf (xs.map (point 1) ++
        marked (Vector.ofFn fun i : Fin n => if i.val ∈ ys then 1 else 0)) msg = 0 ↔
        (q ∈ xs ↔ q ∈ ys) := by
    have sparse : balanceOf (xs.map (point 1)) msg = if q ∈ xs then 1 else 0 :=
      balance_at xs left.nodup small (fun _ => 1) msg q selects
    rw [balanceOf_append, sparse, marked_range,
      balance_at _ List.nodup_range slots (fun i => -(if i ∈ ys then 1 else 0)) msg q selects]
    simp only [List.mem_range]
    by_cases hy : q ∈ ys
    · by_cases hx : q ∈ xs <;> simp [hx, hy, fits q hy]
    · by_cases hx : q ∈ xs <;> simp [hx, hy]
  constructor
  · intro balanced
    apply left.eq_of_mem_iff right
    intro q
    by_cases hq : q < 2^48
    · exact (test _ q (key_iff q hq)).mp (balanced _)
    · exact iff_of_false (fun h => hq (small q h)) (fun h => hq ((fits q h).trans_le bound))
  · intro eq msg
    obtain ⟨q, selects⟩ := query msg
    exact (test msg q selects).mpr (by rw [eq])

end SP1Clean.Export.BootHintBalance
