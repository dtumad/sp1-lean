module

meta import SP1Clean.Semantics.Execution.CheckEventTape
public import SP1Clean.Semantics.Execution.CheckEventTape

/-! # Mixed-tape checks on unordered host observations -/

public section

namespace SP1CleanTest.Core.EventTape
open SP1Clean.Machine SP1Clean.Semantics.EventTape

private def early : CoreSyscallEvent := ⟨9, 65540, 65544, 2, 12, 21, 0⟩
private def late : CoreSyscallEvent := ⟨281, 65548, 65552, 2, 12, 21, 0⟩
def tape : List ExecutionEvent := [.ordinary, .syscall early, .ordinary, .syscall late, .ordinary]

/-- Interleaved ordinary steps have unique positions despite the physical table order. -/
example : check 1 553 [late, early] tape = true := by native_decide

/-- Even matching clocks and call counts cannot authenticate a forged return register. -/
example : check 1 553 [late, {early with result := 1}] tape = false := by native_decide

/-- Moving a retirement across a syscall preserves elapsed work but changes the tape. -/
example : check 1 553 [late, early] [.ordinary, .ordinary, .syscall early, .syscall late, .ordinary] = false := by
  native_decide

/-- A duplicate record cannot substitute for an occurrence at a later clock. -/
example : check 1 553 [early, early] tape = false := by native_decide

/-- Empty and ordinary-only executions still check the public end clock. -/
example : check 41 41 [] [] = true ∧ check 41 49 [] [.ordinary] = true ∧ check 41 48 [] [.ordinary] = false := by
  native_decide

end SP1CleanTest.Core.EventTape
