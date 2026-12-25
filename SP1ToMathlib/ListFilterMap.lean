module

public import Mathlib.Data.List.Nodup

/-! # Preserving occurrences and distinct keys under list filtering

Lean and Mathlib distribute a filter over the output of `flatMap`. The input-side
identity below gives an exact ordered list when unused inputs emit no entries.
A second form compares suffixes when two lists agree on each output list
up to extra empty lists. Both belong alongside `List.filter_flatMap` upstream.

Mathlib's `List.Nodup.filterMap` requires the decoder itself to be injective on successful
inputs. A witness decoder commonly forgets columns instead: a separate source key is distinct
and determines the decoded key. This corollary needs agreement only on list members, and does
not require the encoding function to be injective. It belongs beside `Nodup.filterMap` upstream.
-/

public section

namespace List

/-- Filtering inputs skips exactly the output lists of the rejected inputs. -/
theorem flatMap_filter {α β : Type*} (xs : List α) (keep : α → Bool) (f : α → List β) :
    (xs.filter keep).flatMap f = xs.flatMap (fun x => if keep x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : keep x <;> simp [h, ih]

/-- Extra inputs at the end that produce no output leave every suffix unchanged after
flattening. The cut counts inputs, including those with empty output. -/
theorem flatMap_drop_eq_of_map_eq_append {α β : Type*} (f : α → List β) (start : ℕ)
    {xs ys : List α} {later : List (List β)}
    (same : xs.map f = ys.map f ++ later) (silent : later.flatten = []) :
    (xs.drop start).flatMap f = (ys.drop start).flatMap f := by
  have rest (n : ℕ) : (later.drop n).flatten = [] :=
    flatten_eq_nil_iff.mpr fun _ member =>
      flatten_eq_nil_iff.mp silent _ (mem_of_mem_drop member)
  change ((xs.drop start).map f).flatten = ((ys.drop start).map f).flatten
  rw [map_drop, same, drop_append, flatten_append, rest, append_nil, map_drop]

/-- Inputs with empty output can be omitted without changing order or multiplicities. -/
theorem flatMap_filter_of_eq_nil {α β : Type*} (xs : List α) (keep : α → Bool) (f : α → List β)
    (empty : ∀ x ∈ xs, keep x = false → f x = []) :
    (xs.filter keep).flatMap f = xs.flatMap f := by
  rw [flatMap_filter]
  apply flatMap_congr
  intro x member
  cases h : keep x
  · exact (empty x member h).symm
  · rfl

theorem nodup_filterMap_of_nodup_map {Row Key Code : Type*} (rows : List Row)
    (key : Row → Code) (decode : Row → Option Key) (encode : Key → Code)
    (unique : (rows.map key).Nodup)
    (agrees : ∀ row ∈ rows, ∀ value, decode row = some value → key row = encode value) :
    (rows.filterMap decode).Nodup := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have parts := List.nodup_cons.mp unique
    have tail := ih parts.2 (fun row member => agrees row (List.mem_cons_of_mem _ member))
    cases found : decode row with
    | none => simpa only [List.filterMap_cons, found] using tail
    | some value =>
      simp only [List.filterMap_cons, found, List.nodup_cons]
      refine ⟨?_, tail⟩
      intro member
      obtain ⟨other, otherMem, same⟩ := List.mem_filterMap.mp member
      apply parts.1
      refine List.mem_map.mpr ⟨other, otherMem, ?_⟩
      exact (agrees other (List.mem_cons_of_mem _ otherMem) value same).trans
        (agrees row (List.mem_cons_self ..) value found).symm

end List
