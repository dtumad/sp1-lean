module

public import SP1Clean.Semantics.Execution.SparseTape
public import SP1Clean.Semantics.Host.Keccak

/-! # Sparse replay of the extended supervisor profile -/

@[expose] public section

namespace SP1Clean.Semantics.ExecutionSnapshot
open Machine Soundness.Target

/-- Retire a Keccak label through its supervisor adapter and all other labels through the core interpreter. -/
def supervisorStep? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot)
    (label : ExecutionEvent) : Option ExecutionSnapshot :=
  match label with
  | .syscall call =>
    if call.rawCode = Keccak.code then
      if source.clock % 8 = 1 then do
        let (next, actual) ← Keccak.step? source policy program
        if actual = call then some next else none
      else none
    else nativeStep? policy program source label
  | .ordinary => nativeStep? policy program source label

/-- Replay the supervisor profile, threading the complete guest, host and clock state. -/
def replaySupervisor? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot)
    (events : List ExecutionEvent) : Option ExecutionSnapshot :=
  events.foldlM (supervisorStep? policy program) source

/-- On every tape without Keccak, the extended interpreter computes the original result. -/
theorem replaySupervisor?_eq_native (policy : HostPolicy) (program : GuestProgram)
    (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (only : ∀ call, .syscall call ∈ events → call.rawCode ≠ Keccak.code) :
    replaySupervisor? policy program source events = replayNative? policy program source events := by
  induction events generalizing source with
  | nil => rfl
  | cons e rest ih =>
    have same : supervisorStep? policy program source e = nativeStep? policy program source e := by
      cases e with
      | ordinary => rfl
      | syscall call => simp [supervisorStep?, only call (by simp)]
    simp only [replaySupervisor?, replayNative?, List.foldlM_cons, same]
    cases nativeStep? policy program source e with
    | none => rfl
    | some next => exact ih next (fun call member => only call (List.mem_cons_of_mem _ member))

end SP1Clean.Semantics.ExecutionSnapshot
