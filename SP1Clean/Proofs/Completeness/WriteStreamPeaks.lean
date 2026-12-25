module

public import SP1Clean.Proofs.Completeness.WriteStreamExecution

/-! # Peak output and hook occupancy on arbitrary SP1 execution paths

Output bytes and recorded hook requests grow by appending authenticated WRITE contributions.
Their maximum on a complete segment is therefore bounded by its actual outgoing state.
-/

public section

namespace SP1Clean.WriteEffects
open Semantics Machine

private theorem appends {policy : HostPolicy} {program : GuestProgram} {s t : ExecutionState}
    {es : List ExecutionEvent} (path : ExecutionPath policy program s es t) (kind : ResourceKind)
    (stream : kind = .requests ∨ kind = .outputBytes) : s.resources kind ≤ t.resources kind := by
  have bind := execution_streams path
  rcases stream with rfl | rfl
  · change s.host.requests.length ≤ t.host.requests.length
    rw [bind.requests,List.length_append]
    omega
  · change s.host.io.publicOutput.length + s.host.stdout.length + s.host.stderr.length ≤
      t.host.io.publicOutput.length + t.host.stdout.length + t.host.stderr.length
    rw [bind.publicOutput,bind.stdout,bind.stderr,List.length_append,List.length_append,List.length_append]
    omega

private theorem no_charge (s : ExecutionState) (policy : HostPolicy) (e : ExecutionEvent) (kind : ResourceKind)
    (stream : kind = .requests ∨ kind = .outputBytes) : s.eventResources policy e kind = 0 := by
  rcases stream with rfl | rfl <;> cases e <;> simp only [ExecutionState.eventResources,HostState.eventResources]
  all_goals cases s.host.run policy (.ofSail s.sail) <;> rfl

/-- Output and request occupancy on the entire realized tape is bounded by the last host
state, including ordinary and host steps between any two WRITEs. -/
theorem execution_stream_peaks {policy : HostPolicy} {program : GuestProgram} {s t : ExecutionState}
    {es : List ExecutionEvent} (path : ExecutionPath policy program s es t) (kind : ResourceKind)
    (stream : kind = .requests ∨ kind = .outputBytes) : executionResources policy program s es kind ≤ t.resources kind := by
  have peak : kind.cumulative = false := by rcases stream with rfl | rfl <;> rfl
  induction path with
  | nil => exact Nat.zero_le _
  | cons step tail ih =>
    rw [executionResources_cons step]
    simp only [ResourceUsage.combine,peak,Bool.false_eq_true,↓reduceIte,no_charge _ _ _ _ stream,max_le_iff]
    exact ⟨⟨appends (.cons step tail) kind stream,Nat.zero_le _⟩,appends tail kind stream,ih⟩

end SP1Clean.WriteEffects
