module

public import SP1Clean.Semantics.Specs.Chips.AluX0
public import SP1Clean.Native.Readers.CPUState
public import SP1Clean.Native.Readers.ALUTypeReaderImmutable
public import SP1Clean.Circuits.Channels.Channels
public import SP1Clean.Circuits.Channels.ByteTable
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality

/-! # The `AluX0` chip row as a `GeneralFormalCircuit`

Fast path for ALU instructions writing to `x0` (result discarded). Validates program/register accesses
and advances state only; a single dynamic `opcode` column (range-checked `< 29`) covers every ALU opcode.
Composes `CPUState` and `ALUTypeReaderImmutable` (op_a reads writing 0 to `x0`, op_c gated by
`is_real - imm_c`), plus the LTU byte-range **pull** and `op_a_0 = is_real` forcing gates. -/

public section

open Clean

namespace SP1Clean.AluX0Chip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the `CPUState` reader (pc+4 / clk+8), the LTU `opcode < 29` range check, and the
`ALUTypeReaderImmutable` adapter (op_a/op_b/op_c reads, op_c gated by `is_real - imm_c`), then impose the
`is_real` binary gate and the two `op_a_0` forcing gates (`op_a = x0` on real rows). The opcode fed to the
reader is the committed `opcode` column. Assembles the native `Columns` row. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state input.is_real)
  byteChannel.pullIf input.is_real (⟨4, 1, input.opcode, 29⟩ : ByteRow (Expression (ZMod p)))
  -- `ALUTypeReaderImmutable` is now a `GeneralFormalCircuit` (SC Phase 2pre) — composed via the GFC
  -- `CoeFun` (`subcircuitWithAssertion`), discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.ALUTypeReaderImmutable.circuit
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clkLow, input.state.pc, input.opcode⟩
  assertZero (input.is_real * (input.is_real - 1))
  input.is_real * (input.adapter.op_a_0 - 1) === 0
  (input.is_real - 1) * input.adapter.op_a_0 === 0
  return ⟨input.state, input.adapter, input.opcode, input.is_real⟩

instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit_with {
    -- `ALUTypeReaderImmutable`'s Program fetch pull carries the instruction `RowSpec` guarantee.
    channelsWithGuarantees :=
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

/-- The completed AluX0 row is exactly its threaded input; the chip has no local witness cells. -/
@[circuit_norm] theorem directOutput_eq (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (⟨input.state, input.adapter, input.opcode, input.is_real⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.AluX0Chip
