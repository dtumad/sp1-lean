module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddressOperation
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.MemoryAccess
public import SP1Clean.Circuits.Types.U16MSBOperation
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.FormalModel.Contracts.MemoryAccess
public import SP1Clean.Semantics.Specs.U16MSB

/-! # LoadHalf row and contract

LH and LHU select one halfword of a RAM word and extend it according to the opcode.
-/

public section

open Clean

namespace SP1Clean.LoadHalfChip

/-- Native LoadHalf-chip row in Rust field order. Reader, address and memory columns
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
  /-- Bits 1 and 2 of the address select a halfword in the RAM word. -/
  offset_bit : Vector F 2
  /-- Halfword selected from the previous RAM word before extension. -/
  selected_half : F
  /-- Sign-bit witness for the high limb of the selected value. -/
  msb : Circuits.Types.U16MSBOperation F
  /-- Selects the LH instruction. -/
  is_lh : F
  /-- Selects the LHU instruction. -/
  is_lhu : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The operand reads + threaded reader column blocks. `op_b_val` is the rs1 base-address value, `op_c_imm`
the sign-extended immediate; `state`/`adapter`/`memory_access` are the committed column blocks; `offset_bit`
are bits 1–2 of the address; `selected_half` the selected 16-bit limb; `msb` the witnessed high bit (via
`U16MSBOperation.populate_msb`); `is_lh`/`is_lhu` the signed/unsigned selectors. -/
structure Inputs (F : Type) where
  is_lh : F
  is_lhu : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
  memory_access : Circuits.Types.MemoryAccessCols F
  offset_bit : fields 2 F
  selected_half : F
  /-- Sign bit used by the signed load. -/
  msb : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_lh] Inputs.is_lh
attribute [inherit_doc Columns.is_lhu] Inputs.is_lhu
attribute [inherit_doc Columns.memory_access] Inputs.memory_access
attribute [inherit_doc Columns.offset_bit] Inputs.offset_bit
attribute [inherit_doc Columns.selected_half] Inputs.selected_half
attribute [inherit_doc Columns.state] Inputs.state

/-- The base register value used in the address calculation. -/
@[expose, reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The sign-extended address displacement supplied by the instruction. -/
@[expose, reducible] def Inputs.op_c_imm {F} (i : Inputs F) : Word F := i.adapter.op_c_imm

theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_lh := Eval.eval env input.is_lh
         is_lhu := Eval.eval env input.is_lhu
         state := Eval.eval env input.state
         adapter := Eval.eval env input.adapter
         memory_access := Eval.eval env input.memory_access
         offset_bit := Eval.eval env input.offset_bit
         selected_half := Eval.eval env input.selected_half
         msb := Eval.eval env input.msb } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of a completed LoadHalf row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state
         adapter := Eval.eval env cols.adapter
         address_operation := Eval.eval env cols.address_operation
         memory_access := Eval.eval env cols.memory_access
         offset_bit := Eval.eval env cols.offset_bit
         selected_half := Eval.eval env cols.selected_half
         msb := Eval.eval env cols.msb
         is_lh := Eval.eval env cols.is_lh
         is_lhu := Eval.eval env cols.is_lhu } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The row selector `is_lh + is_lhu` (SP1's `is_real`). -/
@[expose, reducible, circuit_norm] def isReal {F : Type} [Add F] (input : Inputs F) : F := input.is_lh + input.is_lhu

/-- Semantic contract, composed from the sub-circuits' `Spec`s plus the four offset-selection equations,
the `op_a != x0` flag, the `is_lhu·msb` zero-extension gate, and the `is_lh`/`is_lhu`/`is_real` binaries. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  AddressOperation.RowSpec
    ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1], isReal input⟩
    cols.address_operation ∧
  Readers.MemoryAccess.Spec
    ⟨input.memory_access, input.state.clk_high, input.state.clkLow,
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1],
          isReal input⟩
        cols.address_operation)[0],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1],
          isReal input⟩
        cols.address_operation)[1],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, input.offset_bit[0], input.offset_bit[1],
          isReal input⟩
        cols.address_operation)[2],
      input.memory_access.prev_value, isReal input⟩ ∧
  U16MSBOperation.Spec ⟨input.selected_half, ⟨input.msb⟩, input.is_lh⟩ ∧
  Readers.ITypeReader.Spec
    ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
      input.state.pc, input.is_lh * 30 + input.is_lhu * 33,
      input.selected_half, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb⟩ ∧
  ((input.selected_half - input.memory_access.prev_value[0])
      * (input.offset_bit[0] - 1) * (input.offset_bit[1] - 1) = 0 ∧
    (input.selected_half - input.memory_access.prev_value[1])
      * input.offset_bit[0] * (input.offset_bit[1] - 1) = 0 ∧
    (input.selected_half - input.memory_access.prev_value[2])
      * (input.offset_bit[0] - 1) * input.offset_bit[1] = 0 ∧
    (input.selected_half - input.memory_access.prev_value[3])
      * input.offset_bit[0] * input.offset_bit[1] = 0) ∧
  input.adapter.op_a_0 = 0 ∧
  input.is_lhu * input.msb = 0 ∧
  (input.is_lh = 0 ∨ input.is_lh = 1) ∧ (input.is_lhu = 0 ∨ input.is_lhu = 1) ∧
  (isReal input = 0 ∨ isReal input = 1)

/-- The register/immediate operands and RAM word are genuine 64-bit values. Address validity,
non-reservation, two-byte alignment, and offset decomposition follow from `AddressOperation`
together with this chip's literal zero low-offset bit. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    Word.isU64 input.memory_access.prev_value

/-- Prover-side row well-formedness: the address facts + the reader/gadget `Spec`s + the selector
binaries + `op_a_0 = 0` + the offset-selection equations + the `is_lhu·msb` zero-extension gate. -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 64 < 2 ^ 48 ∧
    (isReal input = 1 →
      2 ^ 16 ≤ (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48) ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 2 = 0 ∧
    (input.offset_bit[0] = 0 ∨ input.offset_bit[0] = 1) ∧
    (input.offset_bit[1] = 0 ∨ input.offset_bit[1] = 1) ∧
    2 * input.offset_bit[0].val + 4 * input.offset_bit[1].val
      = (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 8 ∧
    input.memory_access.prev_value[0].val < 2 ^ 16 ∧ input.memory_access.prev_value[1].val < 2 ^ 16 ∧
    input.memory_access.prev_value[2].val < 2 ^ 16 ∧ input.memory_access.prev_value[3].val < 2 ^ 16 ∧
    (input.is_lh = 0 ∨ input.is_lh = 1) ∧ (input.is_lhu = 0 ∨ input.is_lhu = 1) ∧
    (isReal input = 0 ∨ isReal input = 1) ∧
    input.adapter.op_a_0 = 0 ∧
    ((input.selected_half - input.memory_access.prev_value[0])
        * (input.offset_bit[0] - 1) * (input.offset_bit[1] - 1) = 0 ∧
      (input.selected_half - input.memory_access.prev_value[1])
        * input.offset_bit[0] * (input.offset_bit[1] - 1) = 0 ∧
      (input.selected_half - input.memory_access.prev_value[2])
        * (input.offset_bit[0] - 1) * input.offset_bit[1] = 0 ∧
      (input.selected_half - input.memory_access.prev_value[3])
        * input.offset_bit[0] * input.offset_bit[1] = 0) ∧
    input.is_lhu * input.msb = 0 ∧
    U16MSBOperation.Spec ⟨input.selected_half, ⟨input.msb⟩, input.is_lh⟩ ∧
    Readers.CPUState.Spec
      (Readers.CPUState.sequential input.state (isReal input)) ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, input.state.clkLow, 0, 0, 0,
        input.memory_access.prev_value, isReal input⟩ ∧
    Readers.ITypeReader.Spec
      ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
        input.state.pc, input.is_lh * 30 + input.is_lhu * 33,
        input.selected_half, 65535 * input.msb, 65535 * input.msb, 65535 * input.msb⟩

end SP1Clean.LoadHalfChip
