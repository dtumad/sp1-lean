module

public import Mathlib.Data.List.Forall2

/-! # Pointwise meaning of successful optional list traversal

## Gap against upstream

Lean supplies `List.mapM_cons`, and Mathlib supplies `List.Forall₂` and its indexed
characterizations. The equivalence between a successful optional traversal and pointwise
successful observations is missing. It lets readers reason about byte sequences without
unfolding nested option binds at each consumer.
-/

public section

namespace List

theorem mapM_option_eq_some_iff {α β : Type*} (f : α → Option β) (xs : List α) (ys : List β) :
    xs.mapM f = some ys ↔ Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
      cases found : f x <;> cases ys <;>
        simp [mapM_cons, found, Option.bind_eq_some_iff, ih, and_comm]

/-- A successful optional traversal is the dependent map of its actual selected values. -/
theorem mapM_option_eq_attach_map {α β : Type*} (f : α → Option β) (xs : List α)
    (ready : ∀ x ∈ xs, (f x).isSome) :
    xs.mapM f = some (xs.attach.map fun x => (f x.val).get (ready x.val x.property)) := by
  apply (mapM_option_eq_some_iff ..).mpr
  apply forall₂_iff_get.mpr
  refine ⟨by simp,?_⟩
  intro i hi hj
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_attach]
  exact (Option.some_get _).symm

end List
