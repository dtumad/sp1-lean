module

public import SP1Clean.Semantics.Specs.Chips.LoadHalf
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

/-! # The `LoadHalf` chip row as a `GeneralFormalCircuit`

SP1's `LoadHalf` (LH / LHU): `rd ← mem[rs1 + signExtend(imm)]`, 2-byte aligned, the selected 16-bit
limb of the read 64-bit word, sign-extended (LH) or zero-extended (LHU) to 64 bits. The direct sub-word
analogue of `LoadWord`: two offset bits `offset_bit[0..1]` (bits 1–2 of the address) select 1 of the 4
u16 limbs of `prev_value` into the single 16-bit `selected_half`; the `U16MSBOperation` gadget pins the
high bit `msb` of `selected_half` (gated by `is_lh`) to drive the sign extension. The loaded word is
`#v[selected_half, 65535·msb, 65535·msb, 65535·msb]`.

The SP1 memory **bus** access stays 8-byte-aligned: `MemoryAccess` sends/receives the full 4-limb
`prev_value`. Two selectors `is_lh` / `is_lhu` replace the single `is_real` (`is_real = is_lh + is_lhu`);
LH sign-extends, LHU zero-extends (`msb` zeroed by `is_lhu·msb`). The cross-row offline-memory meaning
is derived by `Soundness/TypedMemory.lean`. -/

public section

open Clean

namespace SP1Clean.LoadHalfChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the column blocks as Clean sub-circuits and assemble the extracted `Columns`.
`CPUState` advances pc by 4 / clk by 8; `AddressOperation` computes `rs1 + imm` (offset bits 1–2 =
`offset_bit[0..1]`, bit 0 = 0 since LH is 2-byte aligned); `MemoryAccess` is a read at the 48-bit
address; `U16MSBOperation` pins `msb` to the high bit of `selected_half` (gated by `is_lh`); `ITypeReader`
writes the extended word to `op_a` (opcode `30·is_lh + 33·is_lhu`). The four 2-bit offset-selection gates,
the `op_a != x0` gate, the `is_lhu·msb` zero-extension gate, and the binary gates are imposed directly. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let is_real := isReal input
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state is_real)
  let addr_op ← AddressOperation.circuit
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1], is_real⟩
  let address := AddressOperation.alignedValue
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1], is_real⟩ addr_op
  -- SC Phase 2pre: `MemoryAccess` is now a `GeneralFormalCircuit`, composed via the GFC `CoeFun`
  -- (`subcircuitWithAssertion`), discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.MemoryAccess.circuit
    ⟨input.memory_access, input.state.clk_high,
      input.state.clkLow,
      address[0], address[1], address[2],
      input.memory_access.prev_value, is_real⟩
  assertion U16MSBOperation.circuit ⟨input.selected_half, ⟨input.msb⟩, input.is_lh⟩
  -- SC Phase 2pre: `ITypeReader` is now a `GeneralFormalCircuit`, composed via the GFC `CoeFun`.
  let _ ← Readers.ITypeReader.circuit
    ⟨input.adapter, is_real, is_real, input.state.clk_high,
      input.state.clkLow,
      input.state.pc, input.is_lh * 30 + input.is_lhu * 33,
      input.selected_half, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb⟩
  -- Option B: the op_a (`rd`) write Memory **push** is composed here (factored OUT of the reader), *after*
  -- the memory read + selection, so `isU64 <loaded word>` discharges its requirement. The loaded word is the
  -- sign/zero-extended `selected_half` (the same tuple threaded to `ITypeReader` as `wv0..wv3`).
  assertion Readers.RegisterWrite.circuit
    ⟨input.state.clk_high, input.state.clkLow + 4,
     input.adapter.op_a,
     #v[input.selected_half, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb], is_real⟩
  -- offset selection: `selected_half` = the 2-bit-selected limb of `prev_value`.
  (input.selected_half - input.memory_access.prev_value[0])
    * (input.offset_bit[0] - 1 : Expression (ZMod p)) * (input.offset_bit[1] - 1) === 0
  (input.selected_half - input.memory_access.prev_value[1])
    * input.offset_bit[0] * (input.offset_bit[1] - 1) === 0
  (input.selected_half - input.memory_access.prev_value[2])
    * (input.offset_bit[0] - 1 : Expression (ZMod p)) * input.offset_bit[1] === 0
  (input.selected_half - input.memory_access.prev_value[3])
    * input.offset_bit[0] * input.offset_bit[1] === 0
  input.adapter.op_a_0 === 0
  input.is_lhu * input.msb === 0
  input.is_lh * (input.is_lh - 1) === 0
  input.is_lhu * (input.is_lhu - 1) === 0
  assertZero (is_real * (is_real - 1))
  return ⟨input.state, input.adapter, addr_op, input.memory_access, input.offset_bit,
    input.selected_half, ⟨input.msb⟩, input.is_lh, input.is_lhu⟩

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
        input.memory_access, input.offset_bit, input.selected_half, ⟨input.msb⟩,
        input.is_lh, input.is_lhu⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.LoadHalfChip
