module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddressOperation
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.MemoryAccess
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.FormalModel.Contracts.MemoryAccess

/-! # StoreByte row and contract

SB replaces one byte and preserves the other bytes of the RAM word.
-/

public section

open Clean

namespace SP1Clean.StoreByteChip

/-- Native StoreByte-chip row in Rust field order. Reader, address and memory columns
reuse the native carriers in `Circuits.Types`; the instruction export suite compares complete
constructor rows with released SP1. -/
structure Columns (F : Type) where
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Base register, store operand and displacement. -/
  adapter : Circuits.Types.ITypeReader F
  /-- Address calculation from the base register and instruction displacement. -/
  address_operation : Circuits.Types.AddressOperation F
  /-- Previous RAM word and timestamp evidence at the aligned address. -/
  memory_access : Circuits.Types.MemoryAccessCols F
  /-- Three low address bits locating the access within a RAM word. -/
  offset_bit : Vector F 3
  /-- 16-bit limb containing the byte to replace. -/
  mem_limb : F
  /-- Low byte of the limb before the store. -/
  mem_limb_low_byte : F
  /-- Least significant byte of the source register. -/
  register_low_byte : F
  /-- Change in the selected 16-bit limb caused by replacing one byte. -/
  increment : F
  /-- Full RAM word after replacing the bytes selected by the store. -/
  store_value : Word F
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- State, register adapter and precomputed witnesses for byte replacement. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
  memory_access : Circuits.Types.MemoryAccessCols F
  offset_bit : fields 3 F
  mem_limb : F
  mem_limb_low_byte : F
  register_low_byte : F
  increment : F
  store_value : (Word F)
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.increment] Inputs.increment
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.mem_limb] Inputs.mem_limb
attribute [inherit_doc Columns.mem_limb_low_byte] Inputs.mem_limb_low_byte
attribute [inherit_doc Columns.memory_access] Inputs.memory_access
attribute [inherit_doc Columns.offset_bit] Inputs.offset_bit
attribute [inherit_doc Columns.register_low_byte] Inputs.register_low_byte
attribute [inherit_doc Columns.state] Inputs.state
attribute [inherit_doc Columns.store_value] Inputs.store_value

/-- The base register value used in the address calculation. -/
@[expose, reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The sign-extended address displacement supplied by the instruction. -/
@[expose, reducible] def Inputs.op_c_imm {F} (i : Inputs F) : Word F := i.adapter.op_c_imm

theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_real := Eval.eval env input.is_real
         state := Eval.eval env input.state
         adapter := Eval.eval env input.adapter
         memory_access := Eval.eval env input.memory_access
         offset_bit := Eval.eval env input.offset_bit
         mem_limb := Eval.eval env input.mem_limb
         mem_limb_low_byte := Eval.eval env input.mem_limb_low_byte
         register_low_byte := Eval.eval env input.register_low_byte
         increment := Eval.eval env input.increment
         store_value := Eval.eval env input.store_value } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of a completed StoreByte row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state
         adapter := Eval.eval env cols.adapter
         address_operation := Eval.eval env cols.address_operation
         memory_access := Eval.eval env cols.memory_access
         offset_bit := Eval.eval env cols.offset_bit
         mem_limb := Eval.eval env cols.mem_limb
         mem_limb_low_byte := Eval.eval env cols.mem_limb_low_byte
         register_low_byte := Eval.eval env cols.register_low_byte
         increment := Eval.eval env cols.increment
         store_value := Eval.eval env cols.store_value
         is_real := Eval.eval env cols.is_real } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- High byte of the register low limb: `(op_a_memory.prev_value[0] - register_low_byte)·256⁻¹`. -/
@[expose, reducible] def regHigh (input : Inputs (ZMod p)) : ZMod p :=
  (input.adapter.op_a_memory.prev_value[0] - input.register_low_byte) * (256 : ZMod p)⁻¹

/-- High byte of the memory limb: `(mem_limb - mem_limb_low_byte)·256⁻¹`. -/
@[expose, reducible] def memHigh (input : Inputs (ZMod p)) : ZMod p :=
  (input.mem_limb - input.mem_limb_low_byte) * (256 : ZMod p)⁻¹

/-- The signed byte delta applied to the selected limb. -/
@[expose, reducible] def incr (input : Inputs (ZMod p)) : ZMod p :=
  (input.register_low_byte - input.mem_limb_low_byte) * (1 - input.offset_bit[0])
    + 256 * (input.register_low_byte - memHigh input) * input.offset_bit[0]

/-- Semantic contract. The spine sub-`Spec`s, the (real-row-gated) byte bounds, the mem-limb selection,
the increment identity, the read-modify-write equations, and the `is_real` binary. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  AddressOperation.RowSpec
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], input.is_real⟩
    cols.address_operation ∧
  Readers.MemoryAccess.Spec
    ⟨input.memory_access, input.state.clk_high, input.state.clkLow,
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], input.is_real⟩
        cols.address_operation)[0],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], input.is_real⟩
        cols.address_operation)[1],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], input.is_real⟩
        cols.address_operation)[2],
      input.store_value, input.is_real⟩ ∧
  Readers.ITypeReaderImmutable.Spec
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high, input.state.clkLow,
      input.state.pc, 36⟩ ∧
  (input.is_real = 1 → input.register_low_byte.val < 256 ∧ (regHigh input).val < 256
      ∧ input.mem_limb_low_byte.val < 256 ∧ (memHigh input).val < 256) ∧
  ((input.mem_limb - input.memory_access.prev_value[0])
      * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
    (input.mem_limb - input.memory_access.prev_value[1])
      * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
    (input.mem_limb - input.memory_access.prev_value[2])
      * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
    (input.mem_limb - input.memory_access.prev_value[3])
      * input.offset_bit[1] * input.offset_bit[2] = 0) ∧
  input.increment = (input.register_low_byte - input.mem_limb_low_byte) * (1 - input.offset_bit[0])
      + 256 * (input.register_low_byte
          - (input.mem_limb - input.mem_limb_low_byte) * (256 : ZMod p)⁻¹) * input.offset_bit[0] ∧
  (input.store_value[0] = input.memory_access.prev_value[0]
      + input.increment * (1 - input.offset_bit[1]) * (1 - input.offset_bit[2]) ∧
    input.store_value[1] = input.memory_access.prev_value[1]
      + input.increment * input.offset_bit[1] * (1 - input.offset_bit[2]) ∧
    input.store_value[2] = input.memory_access.prev_value[2]
      + input.increment * (1 - input.offset_bit[1]) * input.offset_bit[2] ∧
    input.store_value[3] = input.memory_access.prev_value[3]
      + input.increment * input.offset_bit[1] * input.offset_bit[2]) ∧
  (input.is_real = 0 ∨ input.is_real = 1)

/-- The register/immediate operands are genuine 64-bit values, and the committed RAM write is a
valid 64-bit word on a real row. Address validity, non-reservation, and exact byte-offset
decomposition follow from `AddressOperation`. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (input.is_real = 1 → Word.isU64 input.store_value)

/-- Prover-side row well-formedness. -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 64 < 2 ^ 48 ∧
    (input.is_real = 1 →
      2 ^ 16 ≤ (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48) ∧
    input.offset_bit[0].val + 2 * input.offset_bit[1].val + 4 * input.offset_bit[2].val
      = (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 8 ∧
    (input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1) ∧
    (input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1) ∧
    (input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1) ∧
    (input.is_real = 0 ∨ input.is_real = 1) ∧
    input.register_low_byte.val < 256 ∧ (regHigh input).val < 256 ∧
    input.mem_limb_low_byte.val < 256 ∧ (memHigh input).val < 256 ∧
    ((input.mem_limb - input.memory_access.prev_value[0])
        * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[1])
        * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[2])
        * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
      (input.mem_limb - input.memory_access.prev_value[3])
        * input.offset_bit[1] * input.offset_bit[2] = 0) ∧
    input.increment = (input.register_low_byte - input.mem_limb_low_byte) * (1 - input.offset_bit[0])
      + 256 * (input.register_low_byte
          - (input.mem_limb - input.mem_limb_low_byte) * (256 : ZMod p)⁻¹) * input.offset_bit[0] ∧
    (input.store_value[0] = input.memory_access.prev_value[0]
        + input.increment * (1 - input.offset_bit[1]) * (1 - input.offset_bit[2]) ∧
      input.store_value[1] = input.memory_access.prev_value[1]
        + input.increment * input.offset_bit[1] * (1 - input.offset_bit[2]) ∧
      input.store_value[2] = input.memory_access.prev_value[2]
        + input.increment * (1 - input.offset_bit[1]) * input.offset_bit[2] ∧
      input.store_value[3] = input.memory_access.prev_value[3]
        + input.increment * input.offset_bit[1] * input.offset_bit[2]) ∧
    Readers.CPUState.Spec
      (Readers.CPUState.sequential input.state input.is_real) ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, input.state.clkLow, 0, 0, 0,
        input.store_value, input.is_real⟩ ∧
    Readers.ITypeReaderImmutable.Spec
      ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high, input.state.clkLow,
        input.state.pc, 36⟩ ∧
    (input.is_real = 1 → input.adapter.op_a.val < 32 ∧ input.state.pc[0].val < 2 ^ 16
      ∧ input.state.pc[1].val < 2 ^ 16 ∧ input.state.pc[2].val < 2 ^ 16) ∧
    (input.is_real = 1 → Word.isU64 input.store_value)

end SP1Clean.StoreByteChip
