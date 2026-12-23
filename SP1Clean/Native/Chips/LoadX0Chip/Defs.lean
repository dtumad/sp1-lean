module

public import SP1Clean.Semantics.Specs.Chips.LoadX0
public import SP1Clean.Native.Operations.AddressOperation
public import SP1Clean.Native.Readers.CPUState
public import SP1Clean.Native.Readers.ITypeReaderImmutable
public import SP1Clean.Native.Readers.MemoryAccess
public import SP1Clean.Circuits.Channels.Channels
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality

/-! # The `LoadX0` chip row as a `GeneralFormalCircuit`

SP1's `LoadX0` is the fast path for **loads whose destination register is `x0`** (the hardwired-zero
register). One chip bundles all seven load opcodes (`LB, LBU, LH, LHU, LW, LWU, LD`) behind seven
mutually-exclusive selectors. The memory read still happens (for side effects / fault checking), but the
loaded value is **discarded** (`wX 0 _` is a no-op), so the only observable effect is `nextPC = pc + 4`.

Composes — as Clean sub-circuits — the `CPUState` reader (pc+4 / clk+8), the `AddressOperation` gadget
(address `= rs1 + imm` truncated to 48 bits, with the three real offset bits), the `MemoryAccess`
primitive (a memory **read**: `new_value = prev_value`, at the computed 48-bit address), and the
`ITypeReaderImmutable` adapter (op_a a source **read**, no write value — the loaded word is never
written). The opcode fed to the reader is the weighted selector sum
`29·is_lb + 32·is_lbu + 30·is_lh + 33·is_lhu + 31·is_lw + 34·is_lwu + 35·is_ld`.

The chip `Spec` is the composition of the sub-circuits' own `Spec`s + the proven selector binaries / the
`is_real`-binary fact + the three per-width alignment equations + the two `op_a_0` forcing gates (which
pin `op_a_0 = is_real`, i.e. `op_a = x0` on real rows). Output is the extracted `Columns`. -/

public section

open Clean

namespace SP1Clean.LoadX0Chip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the four column blocks as Clean sub-circuits and assemble the extracted `Columns`.
`CPUState` advances pc by 4 / clk by 8; `AddressOperation` computes `rs1 + imm` (with the three real
offset bits); `MemoryAccess` is a read (`new_value = prev_value`) at the 48-bit address;
`ITypeReaderImmutable` reads op_a / op_b (opcode the weighted selector sum). The seven selector binaries,
the `is_real` binary, the three per-width alignment gates, and the two `op_a_0` forcing gates are imposed
directly. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let is_real := isReal input
  let opcode := 29 * input.is_lb + 32 * input.is_lbu + 30 * input.is_lh + 33 * input.is_lhu
    + 31 * input.is_lw + 34 * input.is_lwu + 35 * input.is_ld
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state is_real)
  let addr_op ← AddressOperation.circuit
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], is_real⟩
  let address := AddressOperation.alignedValue
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], is_real⟩
    addr_op
  -- `MemoryAccess` is now a `GeneralFormalCircuit` (SC Phase 2pre) — composed via the GFC `CoeFun`
  -- (`subcircuitWithAssertion`), discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.MemoryAccess.circuit
    ⟨input.memory_access, input.state.clk_high,
      input.state.clkLow,
      address[0], address[1], address[2],
      input.memory_access.prev_value, is_real⟩
  -- `ITypeReaderImmutable` is now a `GeneralFormalCircuit` (SC Phase 2pre) — composed via the GFC `CoeFun`,
  -- discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.ITypeReaderImmutable.circuit
    ⟨input.adapter, is_real, is_real, input.state.clk_high,
      input.state.clkLow,
      input.state.pc, opcode⟩
  input.is_lb * (input.is_lb - 1) === 0
  input.is_lbu * (input.is_lbu - 1) === 0
  input.is_lh * (input.is_lh - 1) === 0
  input.is_lhu * (input.is_lhu - 1) === 0
  input.is_lw * (input.is_lw - 1) === 0
  input.is_lwu * (input.is_lwu - 1) === 0
  input.is_ld * (input.is_ld - 1) === 0
  assertZero (is_real * (is_real - 1))
  input.is_ld * input.offset_bit[2] === 0
  (input.is_lw + input.is_lwu + input.is_ld) * input.offset_bit[1] === 0
  (input.is_lh + input.is_lhu + input.is_lw + input.is_lwu + input.is_ld) * input.offset_bit[0] === 0
  is_real * (input.adapter.op_a_0 - 1) === 0
  (is_real - 1) * input.adapter.op_a_0 === 0
  return ⟨input.state, input.adapter, addr_op, input.memory_access, input.offset_bit,
    input.is_lb, input.is_lbu, input.is_lh, input.is_lhu, input.is_lw, input.is_lwu, input.is_ld⟩

/-- Derive the four address witness cells and the complete four-channel interface from `main`. -/
instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit

/-- Folded completed-row layout used by the whole-chip Rust AIR codec. -/
@[circuit_norm] lemma directOutput_eq
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (⟨input.state, input.adapter,
        ⟨⟨varFromOffset (fields 3) offset⟩, var ⟨offset + 3⟩⟩,
        input.memory_access, input.offset_bit, input.is_lb, input.is_lbu,
        input.is_lh, input.is_lhu, input.is_lw, input.is_lwu, input.is_ld⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.LoadX0Chip
