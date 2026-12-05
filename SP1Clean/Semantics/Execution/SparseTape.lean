module

public import SP1Clean.Semantics.Execution.ArithmeticSnapshot
public import SP1Clean.Semantics.Execution.MemoryRetirement
public import SP1Clean.Semantics.Host.Keccak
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

/-- ECALLs admitted by the installed eight-call assembly and by supervisor precompile replay. -/
inductive SyscallProfile where
  | inlineCalls | withKeccak
deriving DecidableEq

/-- Produce the complete successor of the supplied event, including host status, clock, and RAM. -/
def nativeStep? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot) (event : ExecutionEvent)
    (profile : SyscallProfile := .inlineCalls) : Option ExecutionSnapshot :=
  if source.clock % 8 = 1 then
    match event with
    | .ordinary => ordinaryStep? policy program source
    | .syscall call => do
      let (next, actual) ← match profile with
        | .inlineCalls => source.hostStep? policy program
        | .withKeccak =>
          if call.rawCode = Keccak.code then Keccak.step? source policy program
          else source.hostStep? policy program
      if actual = call then some next else none
  else none

/-- Replay a finite mixed tape in order, threading each computed sparse boundary into the next event. -/
def replayNative? (policy : HostPolicy) (program : GuestProgram) (source : ExecutionSnapshot)
    (events : List ExecutionEvent) (profile : SyscallProfile := .inlineCalls) : Option ExecutionSnapshot :=
  events.foldlM (fun current event => nativeStep? policy program current event profile) source

/-- Enabling Keccak preserves the result on every tape without a Keccak label. -/
theorem replayNative?_withKeccak (policy : HostPolicy) (program : GuestProgram)
    (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (inlineOnly : ∀ call, .syscall call ∈ events → call.rawCode ≠ Keccak.code) :
    replayNative? policy program source events .withKeccak = replayNative? policy program source events := by
  induction events generalizing source with
  | nil => rfl
  | cons e rest ih =>
    have same : nativeStep? policy program source e .withKeccak = nativeStep? policy program source e := by
      cases e with
      | ordinary => rfl
      | syscall call => simp [nativeStep?, inlineOnly call (by simp)]
    simp only [replayNative?, List.foldlM_cons, same]
    cases nativeStep? policy program source e with
    | none => rfl
    | some next => exact ih next (fun call member => inlineOnly call (List.mem_cons_of_mem _ member))

end SP1Clean.Semantics.ExecutionSnapshot
