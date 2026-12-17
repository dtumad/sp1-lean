module

public import ToClean.Air.RowConstraints
import Mathlib.Data.List.Forall2

/-! # Arithmetic constraints for Clean's fixed input columns

Clean evaluates a preallocated input program at the physical row index to determine
which columns are fixed. Each such column supplies one linear equation on the original
physical cells. Witness columns and multiplicities keep their native meaning.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.FixedCellConstraints
open WitnessGeneration

variable {F : Type} [FiniteField F] {Input : TypeMap} [ProvableType Input]

/-- Polynomial equality contributed by this column if the generator marks it fixed. -/
def equation (ctx : Clean.Ctx F) (column : Nat) : Cell F → Option (Expression F)
  | .fixed value => some ((Expression.var ⟨column⟩ : Expression F) - .const (value.eval ctx))
  | .witness _ | .multiplicity => none

/-- All verifier-owned column equalities for one preallocated row. -/
def expressions (mode : PreallocatedMode F Input) (i : UInt64) : List (Expression F) :=
  let (cells, steps) := inputCells (mode.input .idx)
  let ctx := inputContext steps (rowEnvironment (.empty F)) i.toNat
  (List.finRange (size Input)).filterMap fun col => equation ctx col.val cells[col.val]

/-- Constrain the fixed columns of one preallocated row, including index-dependent values. -/
def circuit (mode : PreallocatedMode F Input) (i : UInt64) (width : Nat) : FormalAssertion F (fields width) :=
  RowConstraints.assertions width (expressions mode i)

private theorem equation_iff (ctx : Clean.Ctx F) (column : Nat) (cell : Cell F) (row : Array F) :
    (∀ e, equation ctx column cell = some e → e.eval (.fromArray row (.empty F)) = 0) ↔
      cell.FixedMatches ctx (row[column]?.getD 0) := by
  cases cell <;> simp [equation, Cell.FixedMatches, circuit_norm, sub_eq_zero]

/-- The arithmetic assertion accepts exactly the cells required by the original
fixed-input predicate, including its zero extension beyond the physical width. -/
theorem circuit_iff (mode : PreallocatedMode F Input) (i : UInt64) {width : Nat} (row : Vector F width) :
    (circuit mode i width).Spec row ↔
      mode.FixedAt i (fromElements (rowPrefix (size Input) row.toArray)) := by
  change (∀ e ∈ expressions mode i, e.eval (.fromArray row.toArray (.empty F)) = 0) ↔ _
  unfold expressions PreallocatedMode.FixedAt inputCells
  cases built : mode.input .idx #[] with
  | mk cells steps =>
    dsimp only
    simp only [ProvableType.toElements_fromElements, List.forall₂_iff_get, Vector.length_toList,
      true_and, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · intro h col left right
      let k : Fin (size Input) := ⟨col, left⟩
      have spec := (equation_iff (inputContext steps.toList (rowEnvironment (.empty F)) i.toNat)
        col (toElements cells)[col] row.toArray).mp (fun e he => h e ⟨k, he⟩)
      simpa [rowPrefix, k] using spec
    · intro h e used
      obtain ⟨col, found⟩ := used
      apply (equation_iff _ col.val (toElements cells)[col.val] row.toArray).mpr _ e found
      simpa [rowPrefix] using h col.val col.isLt col.isLt

/-- Check the preallocated height and its fixed-column equations on raw physical arrays.
Demand tables have no fixed cells or preallocated height. -/
def TableHolds (c : Component F) (rows : List (Array F)) : Prop :=
  match c.generation with
  | .demand _ => True
  | .preallocated mode => rows.length = mode.height.toNat ∧ ∀ i (h : i < rows.length),
      (circuit mode (UInt64.ofNat i) rows[i].size).Spec ⟨rows[i], rfl⟩

theorem tableHolds_iff (c : Component F) (rows : List (Array F)) :
    TableHolds c rows ↔ c.FixedRowsMatch rows := by
  cases g : c.generation <;> simp [TableHolds, Component.FixedRowsMatch, g, circuit_iff]

end Clean.Air.Flat.FixedCellConstraints
