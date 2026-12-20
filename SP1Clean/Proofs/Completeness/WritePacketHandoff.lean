module

public import SP1Clean.Proofs.Completeness.MixedSyscallRows
public import SP1Clean.Proofs.Completeness.WriteObservations
import SP1Clean.Proofs.Completeness.MixedSyscallHandoff
public import SP1Clean.Proofs.Chips.WritePacket.Formal

/-! # Constructing native WRITE packet headers from mixed Sail executions -/

public section

open Clean

namespace SP1Clean.TraceGen

open Circuit Machine Semantics FormalModel.Shard

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- At an actual WRITE, the released instruction row and the register read feeding the
native header agree with the same execution prefix. Every length and buffer word comes
from that prefix, including untouched snapshot locations. -/
theorem admissibleExecution_writePacket {limits : ResourceLimits} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (execution : AdmissibleExecution limits SP1Prime image source target events)
    {cut : ℕ} {call : CoreSyscallEvent} (present : events[cut]? = some (.syscall call))
    (code : call.rawCode = SyscallKind.write.code) :
    ∃ current frontier length buffer,
      mixedAccessPrefix (policy SP1Prime image) image.program source.realize events cut = some (current, frontier) ∧
      current.sail.get_reg? 12 = some length ∧ WriteObservations.read? current.sail call = some (length, buffer) ∧
      let message := HostCallChip.message (syscallInstruction (p := SP1Prime) frontier call)
      let input := WritePacket.populate message (Word.ofBitVec64 length)
      (∀ data hint, WritePacket.circuit.ProverAssumptions input data hint) ∧
      input.call = message ∧ Address.toNat input.header.clock = call.clock ∧
      input.header.descriptor = Word.ofBitVec64 call.arg1 ∧ input.header.address = Word.ofBitVec64 call.arg2 ∧
      input.read.value = Word.ofBitVec64 length := by
  obtain ⟨current, _, frontier, length, buffer, reached, _, x12, read, _⟩ :=
    WriteObservations.of_admissibleExecution execution present code
  obtain ⟨before, incoming, next, _, same, step, _, _, _, fits, _⟩ :=
    admissibleExecution_syscall_from_prefix execution present
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans reached))
  refine ⟨_, _, length, buffer, reached, x12, read, ?_⟩
  cases step with
  | syscall ran =>
    obtain ⟨pc, host, _, _, dispatched, _, _, rfl⟩ := HostState.step_observations ran
    have kind : host.kind = .write := SyscallKind.code_injective code
    have result := ((HostState.run_eq_some_iff ..).mp dispatched).2.2.2.2.1
    have small : before.clock < 2 ^ 48 := by omega
    let message := HostControl.message (p := SP1Prime) before.clock host
    have word : message.code = #v[2, 0, 0, 0] := by
      change Word.ofBitVec64 host.kind.code = _
      rw [kind]
      rfl
    have returns : message.result = message.code := by
      change Word.ofBitVec64 host.result = Word.ofBitVec64 host.kind.code
      rw [result, kind]
      rfl
    have limit := pow24_lt_sp1Prime
    have high : message.clk_high.val < 2 ^ 24 := by
      change ((before.clock / 2 ^ 24 : ℕ) : ZMod SP1Prime).val < _
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    have low : message.clk_low.val < 2 ^ 24 := by
      change ((before.clock % 2 ^ 24 : ℕ) : ZMod SP1Prime).val < _
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    rw [syscallInstruction_hostMessage]
    obtain ⟨bounded, joined, timestamp, held⟩ := WritePacket.populate_write message (Word.ofBitVec64 length) high low word returns
    exact ⟨fun _ _ => bounded, joined, timestamp.trans (HostControl.message_clock _ _ small), rfl, rfl, held⟩

end SP1Clean.TraceGen
