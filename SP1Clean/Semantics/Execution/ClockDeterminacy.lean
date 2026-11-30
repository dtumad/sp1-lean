module

public import SP1Clean.Semantics.Execution.ExecutionPath

/-! # The complete initial state and final clock determine a finite execution

Deterministic steps share their full state and event. Since every step strictly
advances the natural clock, two runs at the same final clock finish together.
-/

@[expose] public section
namespace SP1Clean.Semantics.ExecutionPath
open SP1Clean.Machine SP1Clean.Soundness.Target

/-- Equality of the final clock suffices to recover the entire authentic tape and
outgoing state; the caller need not identify the number of events in advance. -/
theorem deterministic_of_final_clock {policy : HostPolicy} {program : GuestProgram}
    {source leftEnd rightEnd : ExecutionState} {first second : List ExecutionEvent}
    (left : ExecutionPath policy program source first leftEnd)
    (right : ExecutionPath policy program source second rightEnd) (same : leftEnd.clock = rightEnd.clock) :
    first = second ∧ leftEnd = rightEnd := by
  induction left generalizing second rightEnd with
  | nil =>
    cases right with
    | nil => exact ⟨rfl,rfl⟩
    | cons step rest =>
      have advance := step.clock_lt
      have finish := rest.clock
      omega
  | cons step rest ih =>
    cases right with
    | nil =>
      have advance := step.clock_lt
      have finish := rest.clock
      omega
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := step.deterministic other
      obtain ⟨rfl,rfl⟩ := ih tail same
      exact ⟨rfl,rfl⟩

end SP1Clean.Semantics.ExecutionPath
