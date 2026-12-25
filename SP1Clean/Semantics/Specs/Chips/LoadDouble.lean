module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddressOperation
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.MemoryAccess
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.FormalModel.Contracts.MemoryAccess

/-! # LoadDouble row and contract

LD reads an aligned 64-bit word into the destination register.
-/

public section

open Clean

namespace SP1Clean.LoadDoubleChip

/-- Native LoadDouble-chip row in Rust field order. Reader, address and memory columns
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
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The operand reads + threaded reader column blocks. `op_b_val` is the rs1 base-address value (the
`op_b` register read), `op_c_imm` the sign-extended immediate; `state`/`adapter`/`memory_access` are the
committed CPUState / I-type-adapter / memory-access columns. The `address_operation` block is the
`AddressOperation` sub-circuit's witnessed output, not an input. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
  memory_access : Circuits.Types.MemoryAccessCols F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.memory_access] Inputs.memory_access
attribute [inherit_doc Columns.state] Inputs.state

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
         memory_access := Eval.eval env input.memory_access } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of a completed LoadDouble row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state
         adapter := Eval.eval env cols.adapter
         address_operation := Eval.eval env cols.address_operation
         memory_access := Eval.eval env cols.memory_access
         is_real := Eval.eval env cols.is_real } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Semantic contract, composed from the sub-circuits' `Spec`s. The `AddressOperation` address identity,
the `MemoryAccess` timestamp monotonicity, the `ITypeReader` adapter facts (which carry the load meaning —
`op_a`'s write value is `memory_access.prev_value`), the `op_a != x0` flag, and the `is_real`-binary fact. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  AddressOperation.RowSpec
      ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
      cols.address_operation ∧
  Readers.MemoryAccess.Spec
    ⟨input.memory_access, input.state.clk_high, input.state.clkLow,
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
        cols.address_operation)[0],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
        cols.address_operation)[1],
      (AddressOperation.alignedValue
        ⟨input.op_b_val, input.op_c_imm, 0, 0, 0, input.is_real⟩
        cols.address_operation)[2],
      input.memory_access.prev_value, input.is_real⟩ ∧
  Readers.ITypeReader.Spec
    ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high, input.state.clkLow,
      input.state.pc, 35,
      input.memory_access.prev_value[0], input.memory_access.prev_value[1],
      input.memory_access.prev_value[2], input.memory_access.prev_value[3]⟩ ∧
  input.adapter.op_a_0 = 0 ∧
  (input.is_real = 0 ∨ input.is_real = 1)

/-- The register/immediate operands and RAM word are genuine 64-bit values. Address validity,
non-reservation, and eight-byte alignment follow from `AddressOperation` with three literal zero
offset bits. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    Word.isU64 input.memory_access.prev_value

/-- Prover-side row well-formedness: operand `isU64`s + address-fits bound plus the `is_real` binary selector. -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p)) (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 64 < 2 ^ 48 ∧
    (input.is_real = 1 →
      2 ^ 16 ≤ (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48) ∧
    (Word.toNat input.op_b_val + Word.toNat input.op_c_imm) % 2 ^ 48 % 8 = 0 ∧
    Word.isU64 input.memory_access.prev_value ∧
    (input.is_real = 0 ∨ input.is_real = 1) ∧
    input.adapter.op_a_0 = 0 ∧
    Readers.CPUState.Spec
      (Readers.CPUState.sequential input.state input.is_real) ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, input.state.clkLow, 0, 0, 0,
        input.memory_access.prev_value, input.is_real⟩ ∧
    Readers.ITypeReader.Spec
      ⟨input.adapter, input.is_real, input.is_real, input.state.clk_high, input.state.clkLow,
        input.state.pc, 35,
        input.memory_access.prev_value[0], input.memory_access.prev_value[1],
        input.memory_access.prev_value[2], input.memory_access.prev_value[3]⟩

end SP1Clean.LoadDoubleChip
