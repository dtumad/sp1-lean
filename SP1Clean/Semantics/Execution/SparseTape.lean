module

public import SP1Clean.Semantics.Execution.ArithmeticSnapshot
public import SP1Clean.Semantics.Execution.MemoryRetirement
public import SP1Clean.Semantics.Host.HostSnapshot
public import SP1Clean.Semantics.ISA.InstructionDecode

/-! # Finite replay of a complete native instruction and host tape

Every ordinary event fetches at the incoming PC, uses the verified word parser, checks exact
write permission, executes its sparse family refinement and commits full Sail retirement.
Every syscall event compares the complete label returned by the existing finite host interpreter.
The phase check applies only to actual events, including host calls.
-/

@[expose] public section

namespace SP1Clean.Semantics.SailSnapshot
open LeanRV64D

/-- Select the sparse execute/retire refinement for the decoded official constructor. -/
def retire? (source : SailSnapshot) (pc : BitVec 64) (i : instruction) : Option SailSnapshot :=
  match i with
  | .JAL _ | .JALR _ | .BTYPE _ => controlRetire? source pc i
  | .LOAD _ | .STORE _ => memoryRetire? source pc i
  | _ => arithmeticRetire? source pc i

end SP1Clean.Semantics.SailSnapshot

namespace SP1Clean.Semantics.ExecutionSnapshot
open Machine Soundness.Target LeanRV64D

/-- Run one ordinary instruction from its current PC and full finite state. -/
def ordinaryStep? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot) : Option ExecutionSnapshot := do
  if source.host.exitCode.isSome then none else
    let pc ← source.sail.registers.get? Register.PC
    let word ← program.fetchWord pc
    let i ← InstructionDecode.decode word
    if word = ECALL_ENC || !InstructionWrite.check policy.memory.readOnly source.sail.skeleton.get_reg? i then none else
      let next ← source.sail.retire? pc i
      some ⟨next, source.host, source.clock + ordinarySchedule.duration⟩

/-- Produce the complete successor of the supplied event, including host status, clock, and RAM. -/
def nativeStep? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot) (event : ExecutionEvent) :
    Option ExecutionSnapshot :=
  if source.clock % 8 = 1 then
    match event with
    | .ordinary => ordinaryStep? policy program source
    | .syscall call => do
      let (next, actual) ← source.hostStep? policy program
      if actual = call then some next else none
  else none

/-- Replay a finite mixed tape in order, threading each computed sparse boundary into the next event. -/
def replayNative? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot)
    (events : List ExecutionEvent) : Option ExecutionSnapshot :=
  events.foldlM (nativeStep? policy program) source

end SP1Clean.Semantics.ExecutionSnapshot
