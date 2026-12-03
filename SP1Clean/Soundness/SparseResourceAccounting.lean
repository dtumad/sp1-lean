import SP1Clean.Soundness.WalkSynchronization
import SP1Clean.Semantics.Resources.ExecutionResources

/-! # Cumulative resource charges from sparse authenticated positions

One chronological sparse inventory accounts for additive work at each cut. Natural
charges measure cumulative resources and integer charges measure signed changes.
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

private theorem fold_charges {α M : Type*} [AddMonoid M] (charge : α → M) (rows : List α) (n : M) :
    rows.foldl (fun total row => total + charge row) n = n + (rows.map charge).sum := by
  induction rows generalizing n with
  | nil => simp
  | cons r rs ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

/-- Sum the physical inventory once, counting every occurrence including zero charges.
The dense meter advances at its strictly ordered contributors and stays fixed between them. -/
theorem Walk.sum_charges {α M : Type*} [AddMonoid M] (stamp : α → ℕ) (charge : α → M)
    (rows : List α) (limit : ℕ) (meter : ℕ → M)
    (sorted : rows.Pairwise (fun a b => stamp a < stamp b)) (inside : ∀ r ∈ rows, stamp r < limit)
    (start : meter 0 = 0) (active : ∀ r ∈ rows, meter (stamp r + 1) = meter (stamp r) + charge r)
    (gap : ∀ n < limit, (∀ r ∈ rows, stamp r ≠ n) → meter (n+1) = meter n) :
    meter limit = (rows.map charge).sum := by
  have same := synchronize_fold (fun total r => total + charge r) stamp rows 0 limit sorted inside
    (fun n total => meter n = total) start (fun r hr _ prev => by rw [active r hr,prev])
    (fun n hn absent _ prev => (gap n hn absent).trans prev)
  simpa only [fold_charges,zero_add] using same

/-- The meter at an arbitrary cut counts exactly the earlier stamped rows, retaining
their order and every zero charge. -/
theorem Walk.sum_charges_before {α M : Type*} [AddMonoid M] (stamp : α → ℕ) (charge : α → M)
    (rows : List α) (limit : ℕ) (meter : ℕ → M) (sorted : rows.Pairwise (fun a b => stamp a < stamp b))
    (start : meter 0 = 0) (active : ∀ r ∈ rows, meter (stamp r + 1) = meter (stamp r) + charge r)
    (gap : ∀ n < limit, (∀ r ∈ rows, stamp r ≠ n) → meter (n+1) = meter n) (cut : ℕ) (within : cut ≤ limit) :
    meter cut = (rows.map fun r => if stamp r < cut then charge r else 0).sum := by
  let earlierRows := rows.filter fun r => decide (stamp r < cut)
  have paid := sum_charges stamp charge earlierRows cut meter (sorted.filter _)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) start
    (fun r h => active r (List.mem_filter.mp h).1) (fun n hn absent => gap n (hn.trans_le within) (by
      intro r mem equal
      exact absent r (List.mem_filter.mpr ⟨mem,decide_eq_true (equal ▸ hn)⟩) equal))
  refine paid.trans ?_
  unfold earlierRows
  clear paid sorted start active gap within
  induction rows with
  | nil => rfl
  | cons r rs ih => by_cases earlier : stamp r < cut <;> simp [earlier,ih]

end SP1Clean.Soundness
