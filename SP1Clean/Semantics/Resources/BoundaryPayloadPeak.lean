module

public import SP1Clean.Semantics.Resources.ExecutionResources

/-! # Whole-cut bounds give the boundary payload peak of the execution

A physical verifier can discharge the peak by bounding the complete state after
each retirement. The resource observer assigns this dimension no per-event work.
-/

@[expose] public section

namespace SP1Clean.Semantics
open Machine Soundness.Target

/-- Every complete retirement cut bounds the semantic peak boundary size of this tape. -/
theorem ExecutionPath.boundaryBytes_le_of_cuts {policy : HostPolicy} {program : GuestProgram}
    {source target : ExecutionState} {events : List ExecutionEvent} (path : ExecutionPath policy program source events target)
    (limit : ℕ) (atCut : ∀ i ≤ events.length, ∀ current, executionTrajectory policy program source events i = some current →
      current.boundaryPayload ≤ limit) : executionResources policy program source events .boundaryBytes ≤ limit := by
  induction path with
  | nil => exact Nat.zero_le _
  | @cons source middle target event rest step _ ih =>
    have tail (i) (inside : i ≤ rest.length) (current : ExecutionState)
        (here : executionTrajectory policy program middle rest i = some current) : current.boundaryPayload ≤ limit := by
      apply atCut (i+1) (Nat.succ_le_succ inside) current
      simpa only [executionTrajectory,List.take_succ_cons,replayEvents?,step.replay,Option.bind_some] using here
    have before := atCut 0 (Nat.zero_le _) source rfl
    have after := tail 0 (Nat.zero_le _) middle rfl
    have noWork : source.eventResources policy event .boundaryBytes = 0 := by
      cases event <;> simp only [ExecutionState.eventResources,HostState.eventResources]
      split <;> rfl
    rw [executionResources_cons step]
    simp only [ResourceUsage.combine,ResourceKind.cumulative,Bool.false_eq_true,↓reduceIte,noWork,Nat.max_zero,max_le_iff,ExecutionState.resources]
    exact ⟨before,after,ih tail⟩

end SP1Clean.Semantics
