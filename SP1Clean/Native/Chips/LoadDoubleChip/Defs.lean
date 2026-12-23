module

public import SP1Clean.Semantics.Specs.Chips.LoadDouble
public import SP1Clean.Native.Operations.AddressOperation
public import SP1Clean.Native.Readers.CPUState
public import SP1Clean.Native.Readers.ITypeReader
public import SP1Clean.Native.Readers.MemoryAccess
public import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Circuits.Channels.Channels
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
public import Clean.Gadgets.Equality

/-! # The `LoadDouble` chip row as a `GeneralFormalCircuit`

SP1's `LoadDouble` (LD): `rd ← mem[rs1 + signExtend(imm)]`, 8-byte aligned, full 64-bit word, no
sign-extension. Composes — as Clean sub-circuits — the `CPUState` reader (pc+4 / clk+8), the
`AddressOperation` gadget (address `= rs1 + imm` truncated to 48 bits, offset bits `0`), the
`MemoryAccess` primitive (a memory **read**: `new_value = prev_value`, at the computed 48-bit address),
and the `ITypeReader` adapter with the **loaded word** `memory_access.prev_value` as `op_a`'s write value.
Output is the extracted `Columns` struct.

The chip `Spec` is the composition of the sub-circuits' own `Spec`s + the proven `is_real`-binary fact +
the `op_a != x0` gate; the load *meaning* (`rd = memory_access.prev_value`) is carried by the `ITypeReader`
sub-`Spec` (its write value is the loaded word). The bus's cross-row offline-memory meaning
(`prev_value = actual memory contents at the address`) is derived by
`Soundness/TypedMemory.lean`. -/

public section

open Clean

namespace SP1Clean.LoadDoubleChip

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Compose the four column blocks as Clean sub-circuits and assemble the extracted `Columns`.
`CPUState` advances pc by 4 / clk by 8; `AddressOperation` computes `rs1 + imm` (offset bits `0` — LD is
8-byte aligned); `MemoryAccess` is a read (`new_value = prev_value`) at the 48-bit address; `ITypeReader`
writes the loaded word `memory_access.prev_value` to `op_a` (opcode `35 = LD`). The `op_a != x0` gate and
the `is_real` binary gate are imposed directly. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) := do
  let _ ← Readers.CPUState.circuit (Readers.CPUState.sequential input.state input.is_real)
  let addr_op ← AddressOperation.circuit
    ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
  let address := AddressOperation.alignedValue
    ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩ addr_op
  -- SC Phase 2pre: `MemoryAccess` is now a `GeneralFormalCircuit`, composed via the GFC `CoeFun`
  -- (`subcircuitWithAssertion`), discarding its `unit` output. Its `Spec` (Contracts) is unchanged.
  let _ ← Readers.MemoryAccess.circuit
    ⟨input.memory_access, input.state.clk_high,
      input.state.clkLow,
      address[0], address[1], address[2],
      input.memory_access.prev_value, input.is_real⟩
  -- SC Phase 2pre: `ITypeReader` is now a `GeneralFormalCircuit`, composed via the GFC `CoeFun`.
  let _ ← Readers.ITypeReader.circuit
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high,
      input.state.clkLow,
      input.state.pc, 35,
      input.memory_access.prev_value[0], input.memory_access.prev_value[1],
      input.memory_access.prev_value[2], input.memory_access.prev_value[3]⟩
  -- Option B: the op_a (`rd`) write Memory **push** is composed here (factored OUT of the reader), *after*
  -- the memory read, so `isU64 prev_value` discharges its requirement. The loaded word (no extension for LD)
  -- is the full read value `memory_access.prev_value`.
  assertion Readers.RegisterWrite.circuit
    ⟨input.state.clk_high, input.state.clkLow + 4,
     input.adapter.op_a, input.memory_access.prev_value, input.is_real⟩
  input.adapter.op_a_0 === 0
  assertZero (input.is_real * (input.is_real - 1))
  return ⟨input.state, input.adapter, addr_op, input.memory_access, input.is_real⟩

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
        input.memory_access, input.is_real⟩ :
        Var Columns (ZMod p)) := rfl

end SP1Clean.LoadDoubleChip
