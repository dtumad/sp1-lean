module

public import ToClean.Air.StaticProvider

/-! # Opening just the count column of a fixed payload provider

The input contains the entire physical row. Its payload and eligibility are
preprocessed, so one field element per physical row suffices to reconstruct
the exact original array, including duplicate and padding entries.
-/

@[expose] public section

open Clean

namespace Clean.StaticTable
open Circuit Air.Flat

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- A physical row whose value did not occur earlier publishes its payload with tag one. -/
theorem fixedEntry_of_fresh (t : StaticTable F Row) (i : Fin t.length)
    (fresh : ∀ j : Fin t.length, j.val < i.val → t.row j ≠ t.row i) :
    t.fixedEntry i.val = ⟨t.row i,1⟩ := by
  rw [fixedEntry,dite_eq_left i.isLt]
  dsimp only
  congr 1
  apply ite_eq_right
  rintro repeated
  obtain ⟨j,member,hit⟩ := List.any_eq_true.mp repeated
  have earlier := List.mem_range.mp member
  simp only [dite_eq_left (earlier.trans i.isLt),beq_iff_eq,ProvableType.toElements_inj_iff] at hit
  exact fresh ⟨j,earlier.trans i.isLt⟩ earlier hit

/-- Extract the prover-owned cell from every row in its original order. -/
def payloadCounts (Row : TypeMap) [ProvableType Row] (cells : List (Array F)) : List F :=
  cells.map fun row => row[size (Entry Row)]?.getD 0

/-- Restore the typed fixed columns and their submitted counts. -/
def payloadCells (t : StaticTable F Row) (counts : List F) : List (Array F) :=
  counts.mapIdx fun i c => (toElements (M := ProvablePair (Entry Row) field) (t.fixedEntry i,c)).toArray

private theorem cells_counts (t : StaticTable F Row) (physical : Air.Flat.Table F)
    (fixedEntryAt : ∀ i (hi : i < physical.table.length),
      (fromElements (M := ProvablePair (Entry Row) field)
        (rowPrefix (size (ProvablePair (Entry Row) field)) physical.table[i])).1 = t.fixedEntry i)
    (widthEq : physical.component.width = size (ProvablePair (Entry Row) field)) :
    t.payloadCells (payloadCounts Row physical.table) = physical.table := by
  apply List.ext_getElem
  · simp [payloadCells,payloadCounts]
  · intro i _ hi
    let cells := physical.table[i]
    let Input := ProvablePair (Entry Row) field
    let input : Input F := fromElements (rowPrefix (size Input) cells)
    have first : input.1 = t.fixedEntry i := fixedEntryAt i hi
    have width := (physical.uniform_width cells (List.getElem_mem hi)).trans widthEq
    have restored : (toElements (M := Input) input).toArray = cells := by
      simp only [input,ProvableType.toElements_fromElements]
      apply Array.ext
      · simpa only [Vector.size_toArray] using width.symm
      · intro j _ hj
        change (List.ofFn (fun k : Fin (size Input) => cells[k.val]?.getD 0))[j] = _
        have value := List.getElem_ofFn (f := fun k : Fin (size Input) => cells[k.val]?.getD 0)
          (i := j) (by rw [List.length_ofFn, ← width]; exact hj)
        exact value.trans (by simp [hj])
    have counts : input.2 = cells[size (Entry Row)]?.getD 0 := by
      rw [← restored]
      simp [Input,toElements]
      have sizeEq : (ProvableStruct.structToElements input.1).toArray.size = size (Entry Row) := Vector.size_toArray _
      rw [← sizeEq, Array.getElem?_push_size, Option.getD_some]
    simp only [payloadCells,payloadCounts,List.getElem_mapIdx,List.getElem_map]
    change (toElements (M := Input) (t.fixedEntry i,cells[size (Entry Row)]?.getD 0)).toArray = cells
    rwa [← first,← counts]

/-- Any installed payload provider round trips cell for cell, including its
zero-multiplicity rows. Fixed-column agreement and exact physical widths suffice. -/
theorem payloadCells_counts (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.payloadComponent ch valid bound) :
    t.payloadCells (payloadCounts Row physical.table) = physical.table := by
  apply cells_counts t physical _ (by rw [same]; rfl)
  intro i hi
  have fixed := physical.fixed_rows_match
  rw [same] at fixed
  have height : physical.table.length = t.height := fixed.1
  have atRow := (fixed.2 i hi).input_prefix (row := t.fixedRow .idx) (by rfl)
  exact atRow.trans (t.fixedRow_evalRow bound ⟨i,hi.trans_eq height⟩)

/-- The ordinary membership channel includes the eligibility tag in its message. Its
physical arrays can likewise be restored exactly from the count column alone. -/
theorem membershipCells_counts (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (physical : Air.Flat.Table F) (same : physical.component = t.component bound) :
    t.payloadCells (payloadCounts Row physical.table) = physical.table := by
  apply cells_counts t physical _ (by rw [same]; rfl)
  intro i hi
  have fixed := physical.fixed_rows_match
  rw [same] at fixed
  have height : physical.table.length = t.height := fixed.1
  have atRow := (fixed.2 i hi).input_prefix (row := t.fixedRow .idx) (by rfl)
  exact atRow.trans (t.fixedRow_evalRow bound ⟨i,hi.trans_eq height⟩)

end Clean.StaticTable
