/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.StaticProviderCells

/-! # Checking fixed providers on an arbitrary opening

A membership or payload row is an entry followed by a free read count. Recover
the latter from the very row being checked. A malformed occupied row fails the
comparison, while an unused suffix is unconstrained. The counts need no separate
message or uniqueness premise.
-/

public section

namespace Clean
open Air.Flat Circuit

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row] {m : Nat}

namespace Air.Flat.TableSlots

/-- Decode a complete physical row, returning zeros on missing or ill-sized input.
The caller must still compare the re-encoded row with the submitted cells. -/
def readRow (M : TypeMap) [ProvableType M] (a : Option (Array F)) : M F :=
  let cells := a.getD #[]
  let v : Vector F (size M) := if h : cells.size = size M then ⟨cells, h⟩ else Vector.replicate _ 0
  fromElements v

theorem readRow_encode (x : Row F) :
    readRow Row (some (toElements (M := Row) x).toArray) = x := by
  simp only [readRow, Option.getD_some, Vector.size_toArray, ↓reduceDIte, Vector.mk_toArray,
    ProvableType.fromElements_toElements]

/-- Verify a fixed prefix while keeping the other columns exactly as supplied. -/
def checkPrefix (Suffix : TypeMap) [ProvableType Suffix] (x : Row F) (a : Option (Array F)) : Bool :=
  let suffix := (readRow (ProvablePair Row Suffix) a).2
  a == some (toElements (M := ProvablePair Row Suffix) (x, suffix)).toArray

theorem checkPrefix_iff (Suffix : TypeMap) [ProvableType Suffix] (x : Row F) (a : Option (Array F)) :
    checkPrefix Suffix x a = true ↔
      ∃ y, a = some (toElements (M := ProvablePair Row Suffix) (x, y)).toArray := by
  simp only [checkPrefix, beq_iff_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨y, rfl⟩
    rw [readRow_encode]

end Air.Flat.TableSlots

namespace StaticTable

/-- Compute and check the same free columns as the fixed-provider relation. -/
def checkWiring (flags : Vector F m) (entry : Fin m → Entry Row F) (rows : List (Array F)) : Bool :=
  let data := rows.toArray
  (List.finRange m).all fun i =>
    let a := data[i.val]?
    flags[i.val] == 0 ||
      TableSlots.checkPrefix field (entry i) a

theorem checkWiring_iff (flags : Vector F m) (entry : Fin m → Entry Row F) (rows : List (Array F)) :
    checkWiring flags entry rows = true ↔ ∃ counts, Wired flags entry counts rows := by
  simp only [checkWiring, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, beq_iff_eq,
    List.getElem?_toArray, TableSlots.checkPrefix]
  constructor
  · intro ok
    exact ⟨Vector.ofFn (fun i : Fin m => (TableSlots.readRow (ProvablePair (Entry Row) field) rows[i.val]?).2), fun i on => by
      rw [Vector.getElem_ofFn]
      exact (ok i).resolve_left on⟩
  · rintro ⟨counts, wired⟩ i
    by_cases off : flags[i.val] = 0
    · exact Or.inl off
    right
    rw [wired i off, TableSlots.readRow_encode]

end StaticTable
end Clean
