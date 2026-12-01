module

public import SP1Clean.Semantics.Host.HostSnapshot

/-! # Replaying complete host-call blocks on sparse snapshots

The input labels include claimed registers and return values. Each iteration compares the full
label against the result of the existing finite host interpreter and threads its actual successor.
The returned snapshot realizes exactly the mixed path restricted to this consecutive block of
calls. The empty block preserves the source, including a stopped host.
-/

@[expose] public section

namespace SP1Clean.Semantics.ExecutionSnapshot
open Machine Soundness.Target

/-- Replay a consecutive block of host calls from finite data, preserving the complete sparse
snapshot for the next ordinary instruction. -/
def replayCalls? (policy : HostPolicy) (program : GuestProgram) :
    ExecutionSnapshot → List CoreSyscallEvent → Option ExecutionSnapshot
  | source, [] => some source
  | source, call :: calls => do
      let (next, actual) ← source.hostStep? policy program
      if actual = call then replayCalls? policy program next calls else none

/-- Successful sparse replay has exactly the supplied calls, including their clocks and results. -/
theorem replayCalls?_sound {policy : HostPolicy} {program : GuestProgram}
    (upper : policy.memory.upper = 2 ^ 48) {source target : ExecutionSnapshot}
    {calls : List CoreSyscallEvent} (ran : replayCalls? policy program source calls = some target) :
    ExecutionPath policy program source.realize (calls.map .syscall) target.realize := by
  induction calls generalizing source with
  | nil =>
    cases Option.some.inj ran
    exact .nil _
  | cons call calls ih =>
    simp only [replayCalls?, bind, Option.bind_eq_some_iff] at ran
    obtain ⟨⟨middle, actual⟩, step, tail⟩ := ran
    split at tail
    next eq =>
      change actual = call at eq

      subst actual
      exact .cons (hostStep?_sound upper step) (ih tail)
    next => contradiction

/-- A genuine block of host calls constructs its outgoing finite representation, even when
the semantic path only supplies the realized Sail state. -/
theorem replayCalls?_complete {policy : HostPolicy} {program : GuestProgram}
    (upper : policy.memory.upper = 2 ^ 48) {source : ExecutionSnapshot} {target : ExecutionState}
    {calls : List CoreSyscallEvent} (path : ExecutionPath policy program source.realize (calls.map .syscall) target) :
    ∃ final, replayCalls? policy program source calls = some final ∧ final.realize = target := by
  induction calls generalizing source with
  | nil => exact ⟨source, rfl, (ExecutionPath.nil_iff.mp path).symm⟩
  | cons call calls ih =>
    cases path with
    | cons step tail =>
      cases step with
      | syscall ran =>
        obtain ⟨middle, first, same⟩ := hostStep?_complete upper ran
        obtain ⟨final, rest, endpoint⟩ := ih (same ▸ tail)
        exact ⟨final, by simp [replayCalls?, first, rest], endpoint⟩

/-- The endpoint comparison accepts exactly a path with these particular labels and complete
authenticated endpoints, allowing extensionally equal sparse memories. -/
theorem replayCalls?_equivalent_iff {policy : HostPolicy} {program : GuestProgram}
    (upper : policy.memory.upper = 2 ^ 48) (source target : ExecutionSnapshot) (calls : List CoreSyscallEvent) :
    (replayCalls? policy program source calls).any (·.equivalent target) = true ↔
      ExecutionPath policy program source.realize (calls.map .syscall) target.realize := by
  rw [Option.any_eq_true]
  constructor
  · rintro ⟨final, found, same⟩
    rw [← (equivalent_iff _ _).mp same]
    exact replayCalls?_sound upper found
  · intro path
    obtain ⟨final, found, same⟩ := replayCalls?_complete upper path
    exact ⟨final, found, (equivalent_iff _ _).mpr same⟩

end SP1Clean.Semantics.ExecutionSnapshot
