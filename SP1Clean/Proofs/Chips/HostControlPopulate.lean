module

public import SP1Clean.Semantics.Transition.MicroTime
public import SP1Clean.Proofs.Chips.HostHaltChip.Formal
public import SP1Clean.Proofs.Chips.HostNoopChip.Bridge
import SP1Clean.Semantics.Host.HostExecutionLaws
import Mathlib.Tactic.IntervalCases

/-! # Control-handler rows from successful host execution

The deterministic constructors take an interpreter result and event clock. For HALT, ENTER and VERIFY,
successful dispatch itself discharges the complete handler-domain predicates and computes the
HALT comparison columns. No row contract is supplied to these completeness adapters.
The enclosing event compiler must still match this handoff to its instruction row.
-/

public section

namespace SP1Clean.HostControl

open SP1Clean.Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

/-- Canonical control-call fields; neither control call uses WRITE's length register. -/
@[expose] def message (clock : ℕ) (execution : HostExecution) : HostCallChip.Message (ZMod p) :=
  ⟨(clock / 2 ^ 24 : ℕ), (clock % 2 ^ 24 : ℕ), Word.ofBitVec64 execution.kind.code,
    Word.ofBitVec64 execution.arg1, Word.ofBitVec64 execution.arg2, Word.ofBitVec64 execution.result⟩

theorem message_clock (clock : ℕ) (execution : HostExecution) (fits : clock < 2 ^ 48) :
    Semantics.clkNat (message (p := p) clock execution).clk_high (message clock execution).clk_low = clock := by
  have hp := Fact.out (p := 2 ^ 25 < p)
  have high : clock / 2 ^ 24 < p := by omega
  have low : clock % 2 ^ 24 < p := by omega
  simp only [message, Semantics.clkNat, ZMod.val_natCast_of_lt high, ZMod.val_natCast_of_lt low]
  omega

theorem message_values (clock : ℕ) (execution : HostExecution) :
    Word.toBitVec64 (message (p := p) clock execution).code = execution.kind.code ∧
      Word.toBitVec64 (message (p := p) clock execution).arg1 = execution.arg1 ∧
      Word.toBitVec64 (message (p := p) clock execution).arg2 = execution.arg2 ∧
      Word.toBitVec64 (message (p := p) clock execution).result = execution.result := by
  simp [message, Word.toBitVec64_ofBitVec64]

@[expose] def halt (clock : ℕ) (execution : HostExecution) : HostHaltChip.Inputs (ZMod p) :=
  HostHaltChip.populate (message clock execution)

omit [Fact (2 ^ 25 < p)] in
private theorem encode_zero : Word.ofBitVec64 (p := p) (BitVec.ofNat 64 0) = 0 := by
  apply Vector.ext
  intro index bounded
  interval_cases index <;> simp [Word.ofBitVec64_eq_limbs]

/-- Successful semantic HALT execution is sufficient to construct the complete circuit witness. -/
theorem halt_assumptions_of_run (clock : ℕ) (execution : HostExecution) (kind : execution.kind = .halt)
    (host : HostState) (policy : HostPolicy) (characteristic : policy.characteristic = p)
    (context : HostReadContext) (success : host.run policy context = some execution) :
    HostHaltChip.ProverAssumptions (halt (p := p) clock execution) := by
  have facts := (host.run_eq_some_iff policy context execution).mp success
  have result : execution.result = 0 := by
    simpa [kind, HostState.result, SyscallKind.code] using facts.2.2.2.2.1
  have bounds : execution.arg1.toNat < p ∧ execution.arg1.toNat < 2 ^ 32 := by
    have effect := facts.2.2.2.2.2
    rw [kind, HostState.executeKind, characteristic] at effect
    split_ifs at effect with permitted
    exact permitted
  apply HostHaltChip.populate_assumptions
  refine ⟨?_, ?_, Word.isU64_ofBitVec64 _, ?_⟩
  · simp [message, kind, SyscallKind.code, encode_zero]
  · simp [message, result, encode_zero]
  · change Word.toNat (Word.ofBitVec64 execution.arg1) < HostHaltChip.bound p
    rw [← Word.toBitVec64_toNat (Word.isU64_ofBitVec64 _), Word.toBitVec64_ofBitVec64]
    exact lt_min_iff.mpr bounds

omit [Fact (2 ^ 25 < p)] in
/-- Successful execution supplies every field of the ENTER or VERIFY receiver without auxiliary witness data. -/
theorem noop_spec_of_run (kind : HostNoopChip.Kind) (clock : ℕ) (execution : HostExecution)
    (selected : execution.kind = kind.syscall) (host : HostState) (policy : HostPolicy)
    (context : HostReadContext) (success : host.run policy context = some execution) :
    HostNoopChip.Spec kind (message (p := p) clock execution) := by
  have facts := (host.run_eq_some_iff policy context execution).mp success
  have result := facts.2.2.2.2.1
  cases kind <;> simp [message, selected, result, HostNoopChip.Kind.syscall, SyscallKind.code,
    HostState.result, HostNoopChip.Spec, HostNoopChip.codeWord, HostNoopChip.resultWord, Word.ofBitVec64_eq_limbs]

omit [Fact (2 ^ 25 < p)] in
/-- Successful replay of either no-effect call constructs one row of the shared physical receiver. -/
theorem choice_spec_of_run (kind : HostNoopChip.Kind) (clock : ℕ) (execution : HostExecution)
    (selected : execution.kind = kind.syscall) (host : HostState) (policy : HostPolicy)
    (context : HostReadContext) (success : host.run policy context = some execution) :
    HostNoopChip.ChoiceSpec (message (p := p) clock execution) := by
  have spec := noop_spec_of_run (p := p) kind clock execution selected host policy context success
  cases kind with
  | enter => exact Or.inl spec
  | verify => exact Or.inr spec

end SP1Clean.HostControl
