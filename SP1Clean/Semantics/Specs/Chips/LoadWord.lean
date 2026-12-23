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

/-! # LoadWord row and contract

LW and LWU select the low or high 32 bits of a RAM word and extend the selected word.
-/

public section

open Clean

namespace SP1Clean.LoadWordChip

/-- Native LoadWord-chip row in Rust field order. Reader, address and memory columns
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
  /-- Address bit 2 selects the low or high 32 bits of the RAM word. -/
  offset_bit : F
  /-- The two selected 16-bit limbs before extension. -/
  selected_word : Vector F 2
  /-- Sign-bit witness for the high limb of the selected value. -/
  msb : Circuits.Types.U16MSBOperation F
  /-- Selects the LW instruction. -/
  is_lw : F
  /-- Selects the LWU instruction. -/
  is_lwu : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The threaded reader column blocks + chip-specific witnesses. `state`/`adapter`/`memory_access` are the
committed column blocks; `offset_bit` is bit 2 of the address; `selected_word` the selected 32-bit half;
`msb` the witnessed high bit (via `U16MSBOperation.populate_msb`); `is_lw`/`is_lwu` the signed/unsigned
selectors. The `address_operation` block is the `AddressOperation` sub-circuit's witnessed output, not an
input. The rs1 base-address value (`op_b_val`) and the sign-extended immediate (`op_c_imm`) are **adapter
projections** (`adapter.op_b_memory.prev_value` / `adapter.op_c_imm`), not committed columns — SP1 reads
them from the I-type adapter. -/
structure Inputs (F : Type) where
  is_lw : F
  is_lwu : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
  memory_access : Circuits.Types.MemoryAccessCols F
  offset_bit : F
  selected_word : fields 2 F
  /-- Sign bit used by the signed load. -/
  msb : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_lw] Inputs.is_lw
attribute [inherit_doc Columns.is_lwu] Inputs.is_lwu
attribute [inherit_doc Columns.memory_access] Inputs.memory_access
attribute [inherit_doc Columns.offset_bit] Inputs.offset_bit
attribute [inherit_doc Columns.selected_word] Inputs.selected_word
attribute [inherit_doc Columns.state] Inputs.state

/-- rs1 base-address value = the `op_b` register read (`op_b_memory.prev_value`). -/
@[expose, reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The sign-extended immediate = the I-type adapter's `op_c_imm`. -/
@[expose, reducible] def Inputs.op_c_imm {F} (i : Inputs F) : Word F := i.adapter.op_c_imm

theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_lw := Eval.eval env input.is_lw
         is_lwu := Eval.eval env input.is_lwu
         state := Eval.eval env input.state
         adapter := Eval.eval env input.adapter
         memory_access := Eval.eval env input.memory_access
         offset_bit := Eval.eval env input.offset_bit
         selected_word := Eval.eval env input.selected_word
         msb := Eval.eval env input.msb } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of a completed LoadWord row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state
         adapter := Eval.eval env cols.adapter
         address_operation := Eval.eval env cols.address_operation
         memory_access := Eval.eval env cols.memory_access
         offset_bit := Eval.eval env cols.offset_bit
         selected_word := Eval.eval env cols.selected_word
         msb := Eval.eval env cols.msb
         is_lw := Eval.eval env cols.is_lw
         is_lwu := Eval.eval env cols.is_lwu } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The row selector `is_lw + is_lwu` (SP1's `is_real`). -/
@[expose, reducible, circuit_norm] def isReal {F : Type} [Add F] (input : Inputs F) : F := input.is_lw + input.is_lwu

/-- Semantic contract, composed from the sub-circuits' `Spec`s. The `AddressOperation` address identity +
offset booleans, the `MemoryAccess` timestamp monotonicity, the `U16MSBOperation` high-bit fact, the
`ITypeReader` adapter facts (the extended loaded word), the four offset-selection equations, the
`op_a != x0` flag, the `(is_lw-1)·msb` zero-extension gate, and the `is_lw`/`is_lwu`/`is_real` binaries. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  AddressOperation.RowSpec
      ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, isReal input⟩
      cols.address_operation ∧
  Readers.MemoryAccess.Spec
    ⟨input.memory_access, input.state.clk_high, input.state.clkLow,
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, isReal input⟩
        cols.address_operation)[0],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, isReal input⟩
        cols.address_operation)[1],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, 0, input.offset_bit, isReal input⟩
        cols.address_operation)[2],
      input.memory_access.prev_value, isReal input⟩ ∧
  U16MSBOperation.Spec ⟨input.selected_word[1], ⟨input.msb⟩, input.is_lw⟩ ∧
  Readers.ITypeReader.Spec
    ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
      input.state.pc, input.is_lw * 31 + input.is_lwu * 34,
      input.selected_word[0], input.selected_word[1], 65535 * input.msb, 65535 * input.msb⟩ ∧
  ((input.selected_word[0] - input.memory_access.prev_value[0]) * (input.offset_bit - 1) = 0 ∧
    (input.selected_word[1] - input.memory_access.prev_value[1]) * (input.offset_bit - 1) = 0 ∧
    (input.selected_word[0] - input.memory_access.prev_value[2]) * input.offset_bit = 0 ∧
    (input.selected_word[1] - input.memory_access.prev_value[3]) * input.offset_bit = 0) ∧
  input.adapter.op_a_0 = 0 ∧
  input.msb * (input.is_lw - 1) = 0 ∧
  (input.is_lw = 0 ∨ input.is_lw = 1) ∧ (input.is_lwu = 0 ∨ input.is_lwu = 1) ∧
  (isReal input = 0 ∨ isReal input = 1)

/-- The register/immediate operands and RAM word are genuine 64-bit values. Address validity,
non-reservation, four-byte alignment, and the bit-two offset interpretation follow from
`AddressOperation` together with this chip's two literal zero offset bits. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    Word.isU64 input.memory_access.prev_value

/-- Prover-side row well-formedness (3-arg form): operand `isU64`s + address-fits/alignment + the
`offset_bit` decomposition + the selected-limb 16-bit bounds + the reader/gadget `Spec`s + the selector
binaries + `op_a_0 = 0` + the offset-selection equations + the `(is_lw-1)·msb` zero-extension gate. -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 64 < 2 ^ 48 ∧
    (isReal input = 1 →
      2 ^ 16 ≤ (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48) ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 4 = 0 ∧
    4 * input.offset_bit.val = (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 8 ∧
    Word.isU64 input.memory_access.prev_value ∧
    (input.is_lw = 0 ∨ input.is_lw = 1) ∧ (input.is_lwu = 0 ∨ input.is_lwu = 1) ∧
    (isReal input = 0 ∨ isReal input = 1) ∧
    input.adapter.op_a_0 = 0 ∧
    ((input.selected_word[0] - input.memory_access.prev_value[0]) * (input.offset_bit - 1) = 0 ∧
      (input.selected_word[1] - input.memory_access.prev_value[1]) * (input.offset_bit - 1) = 0 ∧
      (input.selected_word[0] - input.memory_access.prev_value[2]) * input.offset_bit = 0 ∧
      (input.selected_word[1] - input.memory_access.prev_value[3]) * input.offset_bit = 0) ∧
    input.msb * (input.is_lw - 1) = 0 ∧
    U16MSBOperation.Spec ⟨input.selected_word[1], ⟨input.msb⟩, input.is_lw⟩ ∧
    Readers.CPUState.Spec
      (Readers.CPUState.sequential input.state (isReal input)) ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, input.state.clkLow, 0, 0, 0,
        input.memory_access.prev_value, isReal input⟩ ∧
    Readers.ITypeReader.Spec
      ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
        input.state.pc, input.is_lw * 31 + input.is_lwu * 34,
        input.selected_word[0], input.selected_word[1], 65535 * input.msb, 65535 * input.msb⟩

end SP1Clean.LoadWordChip
