module

public import Batteries.Data.List.Lemmas
public import Mathlib.Data.List.Forall2

/-! # The values produced by a successful optional traversal

Batteries characterizes success pointwise. When every read is known to
succeed, the dependent map below constructs the whole result directly.
-/

public section

namespace List

/-- A successful optional traversal is the dependent map of its actual selected values. -/
theorem mapM_option_eq_attach_map {α β : Type*} (f : α → Option β) (xs : List α)
    (ready : ∀ x ∈ xs, (f x).isSome) :
    xs.mapM f = some (xs.attach.map fun x => (f x.val).get (ready x.val x.property)) := by
  apply mapM_eq_some_iff_forall₂.mpr
  apply forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro i hi hj
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_attach]
  exact (Option.some_get _).symm

end List
