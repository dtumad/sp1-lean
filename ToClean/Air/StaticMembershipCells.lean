module

public import ToClean.Air.StaticMembershipTable
public import ToClean.Air.StaticPayloadCells
public import ToClean.Air.PhysicalAssignment

/-! # The free cells of a static membership table

Clean exposes the shape and fixed-column checks on submitted arrays. The missing
converse identifies their entire language with one field count per physical row,
even at ineligible duplicates and padding. This belongs beside StaticTable.component.
-/

@[expose] public section

open Clean

namespace Clean.StaticTable
open Air.Flat Circuit

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

-- The membership constructor copies the count column without allocating
-- witness variables. No nonzero-count hypothesis is allowed here.
private theorem built (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (counts : Vector F t.height) :
    WitnessGeneration.Fits (t.component bound) (t.payloadCells counts.toList) := by
  let f (i : Fin t.height) := counts[i.val]
  let table := t.buildMembership bound f (.empty F)
  let c := t.component bound
  have same : table.table = t.payloadCells counts.toList := by
    let row (x : ProvablePair (Entry Row) field F) :=
      (toElements x).toArray
    refine Eq.trans (b := (t.payloadInputs f).map row) ?_ ?_
    · change (t.payloadInputs f).map (fun x : ProvablePair (Entry Row) field F =>
        c.buildRow x table.data (.empty F)) = _
      exact List.map_congr_left fun x _ => c.buildRow_of_localLength_zero x table.data (.empty F) rfl
    · apply List.ext_getElem
      · simp [StaticTable.payloadCells, StaticTable.payloadInputs_length]
      · intro i hi _
        simp only [List.getElem_map, StaticTable.payloadInputs, List.getElem_ofFn,
          StaticTable.payloadCells, List.getElem_mapIdx, Vector.getElem_toList, f, row]
  rw [← same]
  exact ⟨table.length_le, table.uniform_width, (FixedCellConstraints.tableHolds_iff ..).mpr table.fixed_rows_match⟩

/-- A submitted table has the required dimensions and fixed cells exactly when
it consists of the original tagged entries followed by arbitrary private counts. -/
theorem membership_fits_iff (t : StaticTable F Row) (bound : t.height < UInt64.size)
    (rs : List (Array F)) :
    WitnessGeneration.Fits (t.component bound) rs ↔
      ∃ counts : Vector F t.height, rs = t.payloadCells counts.toList := by
  constructor
  · intro fit
    let physical : Air.Flat.Table F := {
      component := t.component bound
      table := rs
      data := { tables := fun _ n => (rs.map (rowPrefix n)).toArray, publicInput := #[] }
      length_le := fit.1
      uniform_width := fit.2.1
      fixed_rows_match := (FixedCellConstraints.tableHolds_iff ..).mp fit.2.2
      data_consistent := rfl }
    have height : rs.length = t.height := physical.fixed_rows_match.1
    let counts : Vector F t.height := ⟨(payloadCounts Row rs).toArray,
      by simp only [payloadCounts, List.size_toArray, List.length_map, height]⟩
    refine ⟨counts, ?_⟩
    simpa only [counts, Vector.toList_mk, List.toList_toArray] using
      (t.membershipCells_counts bound physical rfl).symm
  · rintro ⟨counts, rfl⟩
    exact built t bound counts

end Clean.StaticTable
