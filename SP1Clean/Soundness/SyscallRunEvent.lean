module

public import SP1Clean.Semantics.Host.HostSail
public import SP1Clean.FormalModel.Contracts.HostCall
public import SP1Clean.Soundness.SyscallRowSemantics
public import SP1Clean.Semantics.Transition.MicroTime

/-! # Identifying a physical ECALL instruction with its actual host event -/

public section

namespace SP1Clean.Soundness
open Semantics

variable {p : ℕ} [Fact p.Prime]

private theorem event_eq (left right : Machine.CoreSyscallEvent)
    (leftLaw : left.PcLaw) (rightLaw : right.PcLaw)
    (clock : left.clock = right.clock) (pc : left.pc = right.pc) (code : left.rawCode = right.rawCode)
    (arg1 : left.arg1 = right.arg1) (arg2 : left.arg2 = right.arg2) (result : left.result = right.result) :
    left = right := by
  have next : left.nextPc = right.nextPc := by
    simp only [Machine.CoreSyscallEvent.PcLaw, Machine.CoreSyscallEvent.syscallId, code, pc] at leftLaw rightLaw
    by_cases h : right.rawCode.toNat % 256 = Machine.haltSyscallId
    · simp only [h, ite_true] at leftLaw rightLaw
      exact leftLaw.trans rightLaw.symm
    · simp only [h, ite_false] at leftLaw rightLaw
      exact leftLaw.trans rightLaw.symm
  cases left
  cases right
  simp only at clock pc code arg1 arg2 result next
  cases clock
  cases pc
  cases code
  cases arg1
  cases arg2
  cases result
  cases next
  rfl

/-- The actual host interpreter and the genuine instruction row have the same complete
semantic event when their operands, result and incoming clock agree. -/
theorem syscall_event_of_run (wrapper : SyscallInstrsChip.Inputs (ZMod p))
    (host : HostState) (policy : HostPolicy) (context : HostReadContext) (execution : HostExecution)
    (observed : context.register 5 = some (Word.toBitVec64 (HostCallChip.message wrapper).code) ∧
      context.register 10 = some (Word.toBitVec64 (HostCallChip.message wrapper).arg1) ∧
      context.register 11 = some (Word.toBitVec64 (HostCallChip.message wrapper).arg2))
    (ran : host.run policy context = some execution)
    (result : execution.result = Word.toBitVec64 (HostCallChip.message wrapper).result)
    (law : (syscallEventOfRow wrapper).RowLaw)
    (clock : ℕ) (atClock : clock = (syscallEventOfRow wrapper).clock) :
    execution.toEvent clock (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage wrapper)) =
      syscallEventOfRow wrapper := by
  have dispatched := (host.run_eq_some_iff policy context execution).mp ran
  apply event_eq _ _ (execution.rowLaw dispatched.2.2.2.2.1 _ _).2.2.1 law.2.2.1 atClock rfl
  · exact Option.some.inj (dispatched.2.1.symm.trans observed.1)
  · exact Option.some.inj (dispatched.2.2.1.symm.trans observed.2.1)
  · exact Option.some.inj (dispatched.2.2.2.1.symm.trans observed.2.2)
  · exact result

end SP1Clean.Soundness
