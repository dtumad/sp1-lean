module

public import SP1Clean.Semantics.Specs.Chips.LoadWord
public import SP1Clean.Native.Operations.AddressOperation
public import SP1Clean.Circuits.Gadgets.U16MSB
public import SP1Clean.Native.Readers.CPUState
public import SP1Clean.Native.Readers.ITypeReader
public import SP1Clean.Native.Readers.MemoryAccess
public import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Circuits.Channels.Channels
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality

/-! # The `LoadWord` chip row as a `GeneralFormalCircuit`

SP1's `LoadWord` (LW / LWU): `rd ← mem[rs1 + signExtend(imm)]`, 4-byte aligned, the selected 32-bit
half of the read 64-bit word, sign-extended (LW) or zero-extended (LWU) to 64 bits. Composes — as Clean
sub-circuits — the `CPUState` reader (pc+4 / clk+8), the `AddressOperation` gadget (address
`= rs1 + imm` truncated to 48 bits, offset bit 2 = `offset_bit` — LW is 4-byte aligned), the
`MemoryAccess` primitive (a memory **read**: `new_value = prev_value`, at the 8-byte-aligned 48-bit
address), the `U16MSBOperation` gadget (the high bit `msb` of `selected_word[1]`, gated by `is_lw`),
and the `ITypeReader` adapter with the **sign/zero-extended loaded word**
`#v[selected_word[0], selected_word[1], 65535·msb, 65535·msb]` as `op_a`'s write value.

The SP1 memory **bus** access stays 8-byte-aligned: `MemoryAccess` sends/receives the full 4-limb
`prev_value`. The sub-word behaviour is in-circuit: `offset_bit` (bit 2 of the address) selects the
low (`prev_value[0..1]`) or high (`prev_value[2..3]`) 32-bit half into `selected_word`, and `msb`
drives the sign extension. Two selectors `is_lw` / `is_lwu` replace the single `is_real`
(`is_real = is_lw + is_lwu`); LW sign-extends, LWU zero-extends (`msb` zeroed by `(is_lw - 1)·msb`).

The chip `Spec` composes the sub-circuits' `Spec`s + the selection equations + the `op_a != x0` gate +
the selector binaries; the load meaning (`rd =` extended `selected_word`) is carried by `ITypeReader`'s
write value. The cross-row offline-memory meaning is derived by `Soundness/TypedMemory.lean`. -/

public section

open Clean

namespace SP1Clean.LoadWordChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the column blocks as Clean sub-circuits and assemble the extracted `Columns`.
`CPUState` advances pc by 4 / clk by 8; `AddressOperation` computes `rs1 + imm` (offset bit 2 =
`offset_bit`); `MemoryAccess` is a read at the 48-bit address; `U16MSBOperation` pins `msb` to the high
bit of `selected_word[1]` (gated by `is_lw`); `ITypeReader` writes the extended word to `op_a` (opcode
`31·is_lw + 34·is_lwu`). The four offset-selection gates, the `op_a != x0` gate, the `(is_lw-1)·msb`
zero-extension gate, and the `is_lw`/`is_lwu`/`is_real` binary gates are imposed directly. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let is_real := isReal input
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state is_real)
  let addr_op ← AddressOperation.circuit
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, is_real⟩
  let address := AddressOperation.alignedValue
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, is_real⟩ addr_op
  -- SC Phase 2pre: `MemoryAccess` is now a `GeneralFormalCircuit`, composed via the GFC `CoeFun`
  -- (`subcircuitWithAssertion`), discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.MemoryAccess.circuit
    ⟨input.memory_access, input.state.clk_high,
      input.state.clkLow,
      address[0], address[1], address[2],
      input.memory_access.prev_value, is_real⟩
  assertion U16MSBOperation.circuit ⟨input.selected_word[1], ⟨input.msb⟩, input.is_lw⟩
  -- SC Phase 2pre: `ITypeReader` is now a `GeneralFormalCircuit`, composed via the GFC `CoeFun`.
  let _ ← Readers.ITypeReader.circuit
    ⟨input.adapter, is_real, is_real, input.state.clk_high,
      input.state.clkLow,
      input.state.pc, input.is_lw * 31 + input.is_lwu * 34,
      input.selected_word[0], input.selected_word[1], 65535 * input.msb, 65535 * input.msb⟩
  -- Option B: the op_a (`rd`) write Memory **push** is composed here (factored OUT of the reader), *after*
  -- the memory read + selection, so `isU64 <loaded word>` discharges its requirement. The loaded word is the
  -- sign/zero-extended `selected_word` (the same tuple threaded to `ITypeReader` as `wv0..wv3`).
  assertion Readers.RegisterWrite.circuit
    ⟨input.state.clk_high, input.state.clkLow + 4,
     input.adapter.op_a,
     #v[input.selected_word[0], input.selected_word[1], 65535 * input.msb, 65535 * input.msb], is_real⟩
  -- offset selection: `selected_word` = low half (offset 0) or high half (offset 1) of `prev_value`.
  (input.selected_word[0] - input.memory_access.prev_value[0]) * (input.offset_bit - 1) === 0
  (input.selected_word[1] - input.memory_access.prev_value[1]) * (input.offset_bit - 1) === 0
  (input.selected_word[0] - input.memory_access.prev_value[2]) * input.offset_bit === 0
  (input.selected_word[1] - input.memory_access.prev_value[3]) * input.offset_bit === 0
  input.adapter.op_a_0 === 0
  input.msb * (input.is_lw - 1) === 0
  input.is_lw * (input.is_lw - 1) === 0
  input.is_lwu * (input.is_lwu - 1) === 0
  assertZero (is_real * (is_real - 1))
  return ⟨input.state, input.adapter, addr_op, input.memory_access, input.offset_bit,
    input.selected_word, ⟨input.msb⟩, input.is_lw, input.is_lwu⟩

instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit_with {
    -- Program joins through `ITypeReader`'s fetch pull; Memory through `MemoryAccess` and
    -- `RegisterWrite`.
    channelsWithGuarantees :=
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

/-- Folded completed-row layout used by the whole-chip Rust AIR codec. -/
@[circuit_norm] lemma directOutput_eq
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (⟨input.state, input.adapter,
        ⟨⟨varFromOffset (fields 3) offset⟩, var ⟨offset + 3⟩⟩,
        input.memory_access, input.offset_bit, input.selected_word, ⟨input.msb⟩,
        input.is_lw, input.is_lwu⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.LoadWordChip
