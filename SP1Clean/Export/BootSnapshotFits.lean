/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Native.Operations.HintQueueSnapshot
public import SP1Clean.Math.SP1Field
public import ToClean.Air.PhysicalAssignment

/-! # Physical cells of the outgoing hint snapshot

The generator fixes the shape of every row, including padding. The six private
pointer limbs and the count occupy the rest of the submitted array. Constraints
on these values belong to the component and its channels.
-/

public section

open Clean

namespace SP1Clean.Export.BootSnapshotFits

open Air.Flat Circuit Semantics HostHintSnapshot

private theorem prefix_eq (r : Array SP1Field) {n : Nat} (width : r.size = n) :
    (rowPrefix n r).toArray = r := by
  apply Array.ext
  · simpa using width.symm
  · intro i _ hi
    simp [rowPrefix, hi]

private theorem row_iff (xs : List Bytes) (i : Fin (inventory (p := SP1Prime) xs).height)
    (r : Array SP1Field) :
    r.size = size Inputs ∧ (generation (p := SP1Prime) xs).FixedAt (UInt64.ofNat i.val)
      (fromElements (rowPrefix (size Inputs) r)) ↔
      ∃ (links : Links SP1Field) (count : SP1Field),
        r = (toElements (M := Inputs) ((fixedShapes xs)[i.val], links, count)).toArray := by
  constructor
  · rintro ⟨width, fixed⟩
    let input : Inputs SP1Field := fromElements (rowPrefix (size Inputs) r)
    have shapeEq := fixed_at xs i input fixed
    refine ⟨input.2.1, input.2.2, ?_⟩
    rw [← shapeEq]
    change r = (toElements (M := Inputs) input).toArray
    simp only [input, ProvableType.toElements_fromElements, prefix_eq r width]
  · rintro ⟨links, count, rfl⟩
    refine ⟨Vector.size_toArray _, ?_⟩
    have restore (v : Vector SP1Field (size Inputs)) : rowPrefix (size Inputs) v.toArray = v :=
      Vector.toArray_inj.mp (prefix_eq _ (Vector.size_toArray v))
    rw [restore, ProvableType.fromElements_toElements]
    exact fixed_of_shape xs i links count

/-- Exact physical acceptance retains the submitted private suffix at every index. -/
theorem fits_iff (xs : List Bytes) (rows : List (Array SP1Field)) :
    WitnessGeneration.Fits (component (p := SP1Prime) xs) rows ↔
      rows.length = (inventory (p := SP1Prime) xs).height ∧
      ∀ i : Fin (inventory (p := SP1Prime) xs).height, ∃ (links : Links SP1Field) (count : SP1Field),
        rows[i.val]? = some (toElements (M := Inputs) ((fixedShapes xs)[i.val], links, count)).toArray := by
  rw [WitnessGeneration.Fits, FixedCellConstraints.tableHolds_iff]
  change (rows.length ≤ UInt64.size ∧ (∀ r ∈ rows, r.size = size Inputs) ∧
    rows.length = (inventory (p := SP1Prime) xs).height ∧
    ∀ i (hi : i < rows.length), (generation (p := SP1Prime) xs).FixedAt (UInt64.ofNat i)
      (fromElements (rowPrefix (size Inputs) rows[i]))) ↔ _
  constructor
  · rintro ⟨_, widths, len, fixed⟩
    refine ⟨len, ?_⟩
    intro i
    have hi := i.isLt.trans_eq len.symm
    simp only [List.getElem?_eq_getElem hi, Option.some.injEq]
    exact (row_iff xs i rows[i.val]).mp ⟨widths _ (List.getElem_mem hi), fixed i.val hi⟩
  · rintro ⟨len, cells⟩
    have atRow (i : Nat) (hi : i < rows.length) :=
      (row_iff xs ⟨i, hi.trans_eq len⟩ rows[i]).mpr (by
        simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using cells ⟨i, hi.trans_eq len⟩)
    refine ⟨len.trans_le (height_bound (p := SP1Prime) xs).le, ?_, len, fun i h => (atRow i h).2⟩
    intro row mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact (atRow i hi).1

end SP1Clean.Export.BootSnapshotFits
