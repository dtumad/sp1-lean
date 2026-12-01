module

public import Mathlib.Data.List.Defs
public import Std.Data.HashMap

/-! # Hash-indexed first matches in a list

A lookup of the constructed index agrees with the ordinary left-to-right list search,
also when several original elements share a key. Clients can reuse the index over a
whole batch of requests. This list-search specification belongs upstream.
-/

@[expose] public section

namespace List
variable {α β : Type*} [BEq β] [Hashable β]

/-- Associate a key to its first original element. Folding from the right makes the first
element the last insertion at a repeated key. -/
def firstIndex (xs : List α) (key : α → β) : Std.HashMap β α :=
  xs.foldr (fun a seen => seen.insert (key a) a) ∅

/-- Reading the hash index recovers the first matching original element. -/
theorem getElem?_firstIndex [LawfulBEq β] (xs : List α) (key : α → β) (query : β) :
    (xs.firstIndex key)[query]? = xs.find? (fun a => key a == query) := by
  induction xs with
  | nil => simp [firstIndex]
  | cons x xs ih =>
    change ((xs.firstIndex key).insert (key x) x)[query]? = _
    rw [Std.HashMap.getElem?_insert,List.find?_cons]
    by_cases same : key x = query
    · simp [same]
    · have miss : (key x == query) = false := Bool.eq_false_iff.mpr (fun yes => same (eq_of_beq yes))
      simp [miss,ih]

end List
