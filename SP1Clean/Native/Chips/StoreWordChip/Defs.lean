module

public import SP1Clean.Semantics.Specs.Chips.StoreWord
public import SP1Clean.Native.Operations.AddressOperation
public import SP1Clean.Native.Readers.CPUState
public import SP1Clean.Native.Readers.ITypeReaderImmutable
public import SP1Clean.Native.Readers.MemoryAccess
public import SP1Clean.Circuits.Channels.Channels
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality

/-! # The `StoreWord` chip row as a `GeneralFormalCircuit`

SP1's `StoreWord` (SW): `mem[rs1 + signExtend(imm)] ← rs2[31:0]`, 4-byte aligned. The **write**
counterpart of `LoadWord`. Composes — as Clean sub-circuits — the `CPUState` reader (pc+4 / clk+8),
the `AddressOperation` gadget (offset bit 2 = `offset_bit`), the `MemoryAccess` primitive (a memory
**write**: `new_value = store_value`, at the 8-byte-aligned 48-bit address), and the
`ITypeReaderImmutable` adapter (op_a = rs2 read, op_b = rs1 read, opcode `38 = SW`).

Because the memory bus access is 8-byte-aligned, `StoreWord` is a **read-modify-write**: `store_value`
merges the low two limbs of rs2 (`adapter.op_a_memory.prev_value[0..1]`) into the `offset_bit`-selected
half of the read `prev_value`, leaving the other half equal to `prev_value`. The bus receives the merged
8-byte `store_value`. -/

public section

open Clean

namespace SP1Clean.StoreWordChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the column blocks as Clean sub-circuits and assemble the extracted `Columns`.
`CPUState` advances pc by 4 / clk by 8; `AddressOperation` computes `rs1 + imm` (offset bit 2 =
`offset_bit`); `MemoryAccess` is a write (`new_value = store_value`) at the 48-bit address;
`ITypeReaderImmutable` reads op_a (rs2) / op_b (rs1) (opcode `38 = SW`). The four read-modify-write
`store_value` merge gates and the `is_real` binary gate are imposed directly. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state input.is_real)
  let addr_op ← AddressOperation.circuit
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_real⟩
  let address := AddressOperation.alignedValue
    ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, input.is_real⟩ addr_op
  -- `MemoryAccess` and `ITypeReaderImmutable` are now `GeneralFormalCircuit`s (SC Phase 2pre) — composed
  -- via the GFC `CoeFun` (`let _ ←` discards the `unit` output). Their `Spec`s (Contracts) are unchanged.
  let _ ← Readers.MemoryAccess.circuit
    ⟨input.memory_access, input.state.clk_high,
      input.state.clkLow,
      address[0], address[1], address[2],
      input.store_value, input.is_real⟩
  let _ ← Readers.ITypeReaderImmutable.circuit
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clkLow,
      input.state.pc, 38⟩
  -- read-modify-write merge: the `offset_bit`-selected half is rs2's low two limbs, the other is `prev_value`.
  (input.store_value[0] - (input.memory_access.prev_value[0]
    + (input.adapter.op_a_memory.prev_value[0] - input.memory_access.prev_value[0]) * (1 - input.offset_bit))) === 0
  (input.store_value[1] - (input.memory_access.prev_value[1]
    + (input.adapter.op_a_memory.prev_value[1] - input.memory_access.prev_value[1]) * (1 - input.offset_bit))) === 0
  (input.store_value[2] - (input.memory_access.prev_value[2]
    + (input.adapter.op_a_memory.prev_value[0] - input.memory_access.prev_value[2]) * input.offset_bit)) === 0
  (input.store_value[3] - (input.memory_access.prev_value[3]
    + (input.adapter.op_a_memory.prev_value[1] - input.memory_access.prev_value[3]) * input.offset_bit)) === 0
  assertZero (input.is_real * (input.is_real - 1))
  return ⟨input.state, input.adapter, addr_op, input.memory_access, input.offset_bit, input.store_value, input.is_real⟩

instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit_with {
    -- Program joins through `ITypeReaderImmutable`'s fetch pull.
    channelsWithGuarantees :=
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

/-- Folded completed-row layout used by the whole-chip Rust AIR codec. -/
@[circuit_norm] lemma directOutput_eq
    (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (⟨input.state, input.adapter,
        ⟨⟨varFromOffset (fields 3) offset⟩, var ⟨offset + 3⟩⟩,
        input.memory_access, input.offset_bit, input.store_value, input.is_real⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.StoreWordChip
