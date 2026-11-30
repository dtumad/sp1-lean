import SP1Clean.Soundness.WalkSynchronization
import SP1Clean.Semantics.Resources.ExecutionResources

/-! # Cumulative resource charges from sparse authenticated positions

One chronological sparse inventory can account for any additive work coordinate. Charges
are natural numbers, so neither a single charge nor their sum is reduced in the base field.
-/

namespace SP1Clean.Soundness

open Machine Semantics Target

private theorem cumulative_boundary (state : ExecutionState) (kind : ResourceKind) (additive : kind.cumulative = true) :
    state.resources kind = 0 := by
  cases kind <;> first | rfl | contradiction

/-- On an actual tape, each successor prefix adds the event's exact charge to any cumulative
coordinate. Occupancy at the cut is already handled by the separate peak coordinates. -/
theorem cumulative_at_succ {policy : HostPolicy} {program : GuestProgram} {source target current next : ExecutionState}
    {events : List ExecutionEvent} {event : ExecutionEvent} {n : ℕ} (path : ExecutionPath policy program source events target)
    (atEvent : events[n]? = some event) (cut : executionTrajectory policy program source events n = some current)
    (step : ExecutionStep policy program current event next) (kind : ResourceKind) (additive : kind.cumulative = true) :
    executionResources policy program source (events.take (n+1)) kind =
      executionResources policy program source (events.take n) kind + current.eventResources policy event kind := by
  obtain ⟨before,atCut,pre,_⟩ := path.replay_split n
  obtain rfl := Option.some.inj (atCut.symm.trans cut)
  rw [List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp atEvent).1,
    (List.getElem?_eq_some_iff.mp atEvent).2,pre.resources_append,executionResources_cons step,executionResources_nil]
  simp only [ResourceUsage.combine,additive,↓reduceIte,cumulative_boundary _ _ additive,ResourceUsage.zero,
    Nat.zero_add,Nat.add_zero]

private theorem fold_charges {α : Type*} (charge : α → ℕ) (rows : List α) (n : ℕ) :
    rows.foldl (fun total row => total + charge row) n = n + (rows.map charge).sum := by
  induction rows generalizing n with
  | nil => simp
  | cons r rs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- Sum the physical inventory once, counting every occurrence including zero charges.
The dense meter advances at its strictly ordered contributors and stays fixed between them. -/
theorem Walk.sum_charges {α : Type*} (stamp charge : α → ℕ) (rows : List α) (limit : ℕ) (meter : ℕ → ℕ)
    (sorted : rows.Pairwise (fun a b => stamp a < stamp b)) (inside : ∀ r ∈ rows, stamp r < limit)
    (start : meter 0 = 0) (active : ∀ r ∈ rows, meter (stamp r + 1) = meter (stamp r) + charge r)
    (gap : ∀ n < limit, (∀ r ∈ rows, stamp r ≠ n) → meter (n+1) = meter n) :
    meter limit = (rows.map charge).sum := by
  have same := synchronize_fold (fun total r => total + charge r) stamp rows 0 limit sorted inside
    (fun n total => meter n = total) start (fun r hr _ prev => by rw [active r hr,prev])
    (fun n hn absent _ prev => (gap n hn absent).trans prev)
  simpa only [fold_charges,Nat.zero_add] using same

end SP1Clean.Soundness
