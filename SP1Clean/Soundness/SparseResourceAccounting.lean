module

import SP1ToMathlib.MultisetWalk.Charges
public import SP1Clean.Semantics.Resources.ExecutionResources

/-! # Cumulative resource charges from sparse authenticated positions

One chronological sparse inventory accounts for additive work at each cut. Natural
charges measure cumulative resources and integer charges measure signed changes.
-/

public section

namespace SP1Clean.Soundness

open Machine Semantics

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

end SP1Clean.Soundness
