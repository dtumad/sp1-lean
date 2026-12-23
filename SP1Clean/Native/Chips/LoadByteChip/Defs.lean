module

public import SP1Clean.Semantics.Specs.Chips.LoadByte
public import SP1Clean.Native.Operations.AddressOperation
public import SP1Clean.Native.Readers.CPUState
public import SP1Clean.Native.Readers.ITypeReader
public import SP1Clean.Native.Readers.MemoryAccess
public import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Circuits.Channels.Channels
public import SP1Clean.Circuits.Channels.ByteTable
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality

/-! # The `LoadByte` chip row as a `GeneralFormalCircuit`

SP1's `LoadByte` (LB / LBU): `rd ← mem[rs1 + signExtend(imm)]`, no alignment, the selected 8-bit byte of
the read 64-bit word, sign-extended (LB) or zero-extended (LBU) to 64 bits. Three offset bits select 1 of
8 bytes: `offset_bit[1..2]` pick the u16 limb (`selected_limb`), `offset_bit[0]` picks the low/high byte
within it. The byte is sub-limb-decomposed (`selected_limb = selected_limb_low_byte + 256·high`, both
U8-range-checked via an inline `ByteOpcode.U8Range` pair) and its sign bit `msb` is pinned by an inline
`ByteOpcode.MSB` byte-bus pull (gated by `is_lb`). The loaded word is
`#v[selected_byte + 65280·msb, 65535·msb, 65535·msb, 65535·msb]` (the byte sign-extends *within* limb 0).

Unlike `LoadWord`/`LoadHalf` (which compose `U16MSBOperation` as a sub-gadget), SP1 inlines the byte-bus
lookups, so this chip emits them directly via `byteChannel.pullIf` (witnessing nothing). -/

public section

open Clean

namespace SP1Clean.LoadByteChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Shared LoadByte row. The only variable operation is the range check on the selected
limb's two bytes. It receives the activity gate followed by the low and high byte expressions. -/
@[expose, circuit_norm] def withByteCheck (input : Var Inputs (ZMod p))
    (check : Expression (ZMod p) → Expression (ZMod p) → Expression (ZMod p) → Circuit (ZMod p) Unit) :
    Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let is_real := isReal input
  let high := (input.selected_limb - input.selected_limb_low_byte)
    * Expression.const ((256 : ZMod p)⁻¹)
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state is_real)
  let addr_op ← AddressOperation.circuit
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], is_real⟩
  let address := AddressOperation.alignedValue
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], is_real⟩
    addr_op
  let _ ← Readers.MemoryAccess.circuit
    ⟨input.memory_access, input.state.clk_high,
      input.state.clkLow,
      address[0], address[1], address[2],
      input.memory_access.prev_value, is_real⟩
  check is_real input.selected_limb_low_byte high
  byteChannel.pullIf input.is_lb
    (⟨5, input.msb, input.selected_byte, 0⟩ : ByteRow (Expression (ZMod p)))
  let _ ← Readers.ITypeReader.circuit
    ⟨input.adapter, is_real, is_real, input.state.clk_high,
      input.state.clkLow,
      input.state.pc, input.is_lb * 29 + input.is_lbu * 32,
      input.selected_byte + 65280 * input.msb, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb⟩
  -- Write the sign- or zero-extended byte after reading the prior memory value.
  assertion Readers.RegisterWrite.circuit
    ⟨input.state.clk_high, input.state.clkLow + 4,
     input.adapter.op_a,
     #v[input.selected_byte + 65280 * input.msb, 65535 * input.msb, 65535 * input.msb,
        65535 * input.msb], is_real⟩
  (input.selected_limb - input.memory_access.prev_value[0])
    * (input.offset_bit[1] - 1 : Expression (ZMod p)) * (input.offset_bit[2] - 1) === 0
  (input.selected_limb - input.memory_access.prev_value[1])
    * input.offset_bit[1] * (input.offset_bit[2] - 1) === 0
  (input.selected_limb - input.memory_access.prev_value[2])
    * (input.offset_bit[1] - 1 : Expression (ZMod p)) * input.offset_bit[2] === 0
  (input.selected_limb - input.memory_access.prev_value[3])
    * input.offset_bit[1] * input.offset_bit[2] === 0
  input.selected_byte - (input.offset_bit[0] * high
    + ((1 : Expression (ZMod p)) - input.offset_bit[0]) * input.selected_limb_low_byte) === 0
  input.adapter.op_a_0 === 0
  input.is_lbu * input.msb === 0
  -- Keep both pull gates visible to Clean's shallow channel requirements.
  assertZero (input.is_lb * (input.is_lb - 1))
  input.is_lbu * (input.is_lbu - 1) === 0
  assertZero (is_real * (is_real - 1))
  return ⟨input.state, input.adapter, addr_op, input.memory_access, input.offset_bit,
    input.selected_limb, input.selected_limb_low_byte, input.selected_byte, input.msb,
    input.is_lb, input.is_lbu⟩

/-- SP1 checks both selected-limb bytes with a single U8Range request. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) :=
  withByteCheck input fun gate low high =>
    byteChannel.pullIf gate (⟨3, 0, low, high⟩ : ByteRow (Expression (ZMod p)))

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
        input.memory_access, input.offset_bit, input.selected_limb,
        input.selected_limb_low_byte, input.selected_byte, input.msb,
        input.is_lb, input.is_lbu⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.LoadByteChip
