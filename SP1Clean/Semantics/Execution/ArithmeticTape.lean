module

public import SP1Clean.Semantics.Execution.ArithmeticSnapshot
public import SP1Clean.Semantics.Host.HostSnapshot
public import SP1Clean.Semantics.ISA.InstructionDecode

/-! # Sparse replay of register arithmetic interleaved with host calls

Ordinary labels fetch and decode the committed instruction word. The generated arithmetic execute
stage handles the register families; control transfers and RAM instructions await their own sparse
execute refinements. Host calls use the finite host interpreter and compare its complete event.
-/

@[expose] public section

namespace SP1Clean.Semantics.ExecutionSnapshot
open Machine Soundness.Target LeanRV64D

/-- Fetch and run one arithmetic instruction at the actual PC with the current host status. -/
def arithmeticStep? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot) : Option ExecutionSnapshot := do
  if source.host.exitCode.isSome then none else
    let pc ← source.sail.registers.get? Register.PC
    let word ← program.fetchWord pc
    let i ← InstructionDecode.decode word
    if word = ECALL_ENC || !InstructionWrite.check policy.memory.readOnly source.sail.skeleton.get_reg? i then none else
      let next ← source.sail.arithmeticRetire? pc i
      some ⟨next, source.host, source.clock + ordinarySchedule.duration⟩

/-- Replay a mixed tape whose ordinary occurrences use generated register-arithmetic execute functions. -/
def replayArithmetic? (policy : HostPolicy) (program : GuestProgram) :
    ExecutionSnapshot → List ExecutionEvent → Option ExecutionSnapshot
  | source, [] => some source
  | source, .ordinary :: events => do
    let next ← arithmeticStep? policy program source
    replayArithmetic? policy program next events
  | source, .syscall call :: events => do
    let (next, actual) ← source.hostStep? policy program
    if actual = call then replayArithmetic? policy program next events else none

end SP1Clean.Semantics.ExecutionSnapshot
