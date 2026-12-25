module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddressOperation
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.MemoryAccess
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.FormalModel.Contracts.MemoryAccess

/-! # LoadByte row and contract

LB and LBU select one byte of a RAM word and extend it according to the opcode.
-/

public section

open Clean

namespace SP1Clean.LoadByteChip

/-- Native LoadByte-chip row in Rust field order. Reader, address and memory columns
reuse the native carriers in `Circuits.Types`; the instruction export suite compares complete
constructor rows with released SP1. -/
structure Columns (F : Type) where
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Base register, load destination and displacement. -/
  adapter : Circuits.Types.ITypeReader F
  /-- Address calculation from the base register and instruction displacement. -/
  address_operation : Circuits.Types.AddressOperation F
  /-- Previous RAM word and timestamp evidence at the aligned address. -/
  memory_access : Circuits.Types.MemoryAccessCols F
  /-- Three low address bits locating the access within a RAM word. -/
  offset_bit : Vector F 3
  /-- 16-bit limb containing the requested byte. -/
  selected_limb : F
  /-- Low byte used to split the selected limb. -/
  selected_limb_low_byte : F
  /-- Byte extracted from the previous RAM word before extension. -/
  selected_byte : F
  /-- Sign bit used by the signed load. -/
  msb : F
  /-- Selects the LB instruction. -/
  is_lb : F
  /-- Selects the LBU instruction. -/
  is_lbu : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- State, register adapter and precomputed witnesses for byte selection and extension. -/
structure Inputs (F : Type) where
  is_lb : F
  is_lbu : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
  memory_access : Circuits.Types.MemoryAccessCols F
  offset_bit : fields 3 F
  selected_limb : F
  selected_limb_low_byte : F
  selected_byte : F
  msb : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_lb] Inputs.is_lb
attribute [inherit_doc Columns.is_lbu] Inputs.is_lbu
attribute [inherit_doc Columns.memory_access] Inputs.memory_access
attribute [inherit_doc Columns.msb] Inputs.msb
attribute [inherit_doc Columns.offset_bit] Inputs.offset_bit
attribute [inherit_doc Columns.selected_byte] Inputs.selected_byte
attribute [inherit_doc Columns.selected_limb] Inputs.selected_limb
attribute [inherit_doc Columns.selected_limb_low_byte] Inputs.selected_limb_low_byte
attribute [inherit_doc Columns.state] Inputs.state

/-- The base register value used in the address calculation. -/
@[expose, reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The sign-extended address displacement supplied by the instruction. -/
@[expose, reducible] def Inputs.op_c_imm {F} (i : Inputs F) : Word F := i.adapter.op_c_imm

theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_lb := Eval.eval env input.is_lb
         is_lbu := Eval.eval env input.is_lbu
         state := Eval.eval env input.state
         adapter := Eval.eval env input.adapter
         memory_access := Eval.eval env input.memory_access
         offset_bit := Eval.eval env input.offset_bit
         selected_limb := Eval.eval env input.selected_limb
         selected_limb_low_byte := Eval.eval env input.selected_limb_low_byte
         selected_byte := Eval.eval env input.selected_byte
         msb := Eval.eval env input.msb } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of a completed LoadByte row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state
         adapter := Eval.eval env cols.adapter
         address_operation := Eval.eval env cols.address_operation
         memory_access := Eval.eval env cols.memory_access
         offset_bit := Eval.eval env cols.offset_bit
         selected_limb := Eval.eval env cols.selected_limb
         selected_limb_low_byte := Eval.eval env cols.selected_limb_low_byte
         selected_byte := Eval.eval env cols.selected_byte
         msb := Eval.eval env cols.msb
         is_lb := Eval.eval env cols.is_lb
         is_lbu := Eval.eval env cols.is_lbu } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Enable one physical byte load when either signed or unsigned selection is active. -/
@[expose, reducible, circuit_norm] def isReal {F : Type} [Add F] (input : Inputs F) : F := input.is_lb + input.is_lbu

/-- The sub-limb high byte `(selected_limb - selected_limb_low_byte)·256⁻¹` (over the field). -/
@[expose, reducible] def highByte (input : Inputs (ZMod p)) : ZMod p :=
  (input.selected_limb - input.selected_limb_low_byte) * (256 : ZMod p)⁻¹

/-- Semantic contract. The spine sub-`Spec`s, the (real-row-gated) byte bounds, the (LB-gated) sign-bit
fact, the four limb-selection equations, the byte-mux equation, the `op_a != x0` flag, the `is_lbu·msb`
zero-extension gate, and the selector binaries. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  AddressOperation.RowSpec
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], isReal input⟩
    cols.address_operation ∧
  Readers.MemoryAccess.Spec
    ⟨input.memory_access, input.state.clk_high, input.state.clkLow,
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], isReal input⟩
        cols.address_operation)[0],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], isReal input⟩
        cols.address_operation)[1],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
          input.offset_bit[2], isReal input⟩
        cols.address_operation)[2],
      input.memory_access.prev_value, isReal input⟩ ∧
  Readers.ITypeReader.Spec
    ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
      input.state.pc, input.is_lb * 29 + input.is_lbu * 32,
      input.selected_byte + 65280 * input.msb, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb⟩ ∧
  (isReal input = 1 → input.selected_limb_low_byte.val < 256 ∧ (highByte input).val < 256
      ∧ input.selected_byte.val < 256) ∧
  (input.is_lb = 1 → (input.msb = 0 ∨ input.msb = 1) ∧ (input.msb = 1 ↔ 128 ≤ input.selected_byte.val)) ∧
  ((input.selected_limb - input.memory_access.prev_value[0])
      * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
    (input.selected_limb - input.memory_access.prev_value[1])
      * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
    (input.selected_limb - input.memory_access.prev_value[2])
      * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
    (input.selected_limb - input.memory_access.prev_value[3])
      * input.offset_bit[1] * input.offset_bit[2] = 0) ∧
  input.selected_byte = input.offset_bit[0] * highByte input
      + (1 - input.offset_bit[0]) * input.selected_limb_low_byte ∧
  input.adapter.op_a_0 = 0 ∧
  input.is_lbu * input.msb = 0 ∧
  (input.is_lb = 0 ∨ input.is_lb = 1) ∧ (input.is_lbu = 0 ∨ input.is_lbu = 1) ∧
  (isReal input = 0 ∨ isReal input = 1)

/-- The register/immediate operands and RAM word are genuine 64-bit values. Address validity,
non-reservation, and offset decomposition are conclusions of the composed `AddressOperation` AIR. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    Word.isU64 input.memory_access.prev_value

/-- Prover-side row well-formedness: the address facts + selector binaries + `op_a_0 = 0` + the byte
value bounds + the branch-correct signed/unsigned byte facts + the limb-selection / byte-mux
equations + the reader `Spec`s. The non-reserved-address lower bound is real-row-gated, matching
`AddressOperation`'s inverse gate; `LB` alone ties `msb` to the selected byte's high bit, while
`LBU` requires `msb = 0`. -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 64 < 2 ^ 48 ∧
    (isReal input = 1 →
      2 ^ 16 ≤ (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48) ∧
    input.offset_bit[0].val + 2 * input.offset_bit[1].val + 4 * input.offset_bit[2].val
      = (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 8 ∧
    (input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1) ∧
    (input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1) ∧
    (input.offset_bit[2] = 0 ∨ input.offset_bit[2] = 1) ∧
    Word.isU64 input.memory_access.prev_value ∧
    (input.is_lb = 0 ∨ input.is_lb = 1) ∧ (input.is_lbu = 0 ∨ input.is_lbu = 1) ∧
    (isReal input = 0 ∨ isReal input = 1) ∧
    input.adapter.op_a_0 = 0 ∧
    input.selected_limb_low_byte.val < 256 ∧ (highByte input).val < 256 ∧ input.selected_byte.val < 256 ∧
    (input.msb = 0 ∨ input.msb = 1) ∧
    (input.is_lb = 1 → (input.msb = 1 ↔ 128 ≤ input.selected_byte.val)) ∧
    (input.is_lbu = 1 → input.msb = 0) ∧
    ((input.selected_limb - input.memory_access.prev_value[0])
        * (input.offset_bit[1] - 1) * (input.offset_bit[2] - 1) = 0 ∧
      (input.selected_limb - input.memory_access.prev_value[1])
        * input.offset_bit[1] * (input.offset_bit[2] - 1) = 0 ∧
      (input.selected_limb - input.memory_access.prev_value[2])
        * (input.offset_bit[1] - 1) * input.offset_bit[2] = 0 ∧
      (input.selected_limb - input.memory_access.prev_value[3])
        * input.offset_bit[1] * input.offset_bit[2] = 0) ∧
    input.selected_byte = input.offset_bit[0] * highByte input
        + (1 - input.offset_bit[0]) * input.selected_limb_low_byte ∧
    Readers.CPUState.Spec
      (Readers.CPUState.sequential input.state (isReal input)) ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, input.state.clkLow, 0, 0, 0,
        input.memory_access.prev_value, isReal input⟩ ∧
    Readers.ITypeReader.Spec
      ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
        input.state.pc, input.is_lb * 29 + input.is_lbu * 32,
        input.selected_byte + 65280 * input.msb, 65535 * input.msb, 65535 * input.msb,
        65535 * input.msb⟩

end SP1Clean.LoadByteChip
