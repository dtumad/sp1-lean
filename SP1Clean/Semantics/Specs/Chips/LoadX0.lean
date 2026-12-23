module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddressOperation
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.MemoryAccess
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.FormalModel.Contracts.MemoryAccess

/-! # LoadX0 row and contract

Loads into x0 still check the address and read memory. The destination discards the value.
-/

public section

open Clean

namespace SP1Clean.LoadX0Chip

/-- Native LoadX0-chip row (Rust field order). A bespoke reader-only row: the `ITypeReader` block is
read through both `ITypeReader` and `ITypeReaderImmutable` assertion families, there is no value
logic, and the seven per-width selectors replace a single `is_real`. The reader, address and memory blocks use native-owned shared column types. -/
structure Columns (F : Type) where
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Base register and immediate for the load that discards its result. -/
  adapter : Circuits.Types.ITypeReader F
  /-- Address calculation from the base register and instruction displacement. -/
  address_operation : Circuits.Types.AddressOperation F
  /-- Previous RAM word and timestamp evidence at the aligned address. -/
  memory_access : Circuits.Types.MemoryAccessCols F
  /-- Three low address bits locating the access within a RAM word. -/
  offset_bit : Vector F 3
  /-- Selects the LB instruction. -/
  is_lb : F
  /-- Selects the LBU instruction. -/
  is_lbu : F
  /-- Selects the LH instruction. -/
  is_lh : F
  /-- Selects the LHU instruction. -/
  is_lhu : F
  /-- Selects the LW instruction. -/
  is_lw : F
  /-- Selects the LWU instruction. -/
  is_lwu : F
  /-- Selects the LD instruction. -/
  is_ld : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The operand reads + threaded reader column blocks. `op_b_val` is the rs1 base-address value (the
`op_b` register read), `op_c_imm` the sign-extended immediate; the seven selectors flag the active load
opcode; `state`/`adapter`/`memory_access` are the committed CPUState / I-type-adapter / memory-access
columns, `offset_bit` the low 3 bits of the address. The `address_operation` block is the
`AddressOperation` sub-circuit's witnessed output, not an input. -/
structure Inputs (F : Type) where
  is_lb : F
  is_lbu : F
  is_lh : F
  is_lhu : F
  is_lw : F
  is_lwu : F
  is_ld : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
  memory_access : Circuits.Types.MemoryAccessCols F
  offset_bit : fields 3 F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_lb] Inputs.is_lb
attribute [inherit_doc Columns.is_lbu] Inputs.is_lbu
attribute [inherit_doc Columns.is_ld] Inputs.is_ld
attribute [inherit_doc Columns.is_lh] Inputs.is_lh
attribute [inherit_doc Columns.is_lhu] Inputs.is_lhu
attribute [inherit_doc Columns.is_lw] Inputs.is_lw
attribute [inherit_doc Columns.is_lwu] Inputs.is_lwu
attribute [inherit_doc Columns.memory_access] Inputs.memory_access
attribute [inherit_doc Columns.offset_bit] Inputs.offset_bit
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
         is_lh := Eval.eval env input.is_lh
         is_lhu := Eval.eval env input.is_lhu
         is_lw := Eval.eval env input.is_lw
         is_lwu := Eval.eval env input.is_lwu
         is_ld := Eval.eval env input.is_ld
         state := Eval.eval env input.state
         adapter := Eval.eval env input.adapter
         memory_access := Eval.eval env input.memory_access
         offset_bit := Eval.eval env input.offset_bit } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of a completed LoadX0 row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state
         adapter := Eval.eval env cols.adapter
         address_operation := Eval.eval env cols.address_operation
         memory_access := Eval.eval env cols.memory_access
         offset_bit := Eval.eval env cols.offset_bit
         is_lb := Eval.eval env cols.is_lb
         is_lbu := Eval.eval env cols.is_lbu
         is_lh := Eval.eval env cols.is_lh
         is_lhu := Eval.eval env cols.is_lhu
         is_lw := Eval.eval env cols.is_lw
         is_lwu := Eval.eval env cols.is_lwu
         is_ld := Eval.eval env cols.is_ld } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The umbrella `is_real` selector — the sum of the seven mutually-exclusive opcode flags. -/
@[expose, reducible, circuit_norm] def isReal {F : Type} [Add F] (input : Inputs F) : F :=
  input.is_lb + input.is_lbu + input.is_lh + input.is_lhu + input.is_lw + input.is_lwu + input.is_ld

/-- The weighted opcode value fed to the reader's Program bus. -/
@[expose, reducible] def opcodeVal (input : Inputs (ZMod p)) : ZMod p :=
  29 * input.is_lb + 32 * input.is_lbu + 30 * input.is_lh + 33 * input.is_lhu
    + 31 * input.is_lw + 34 * input.is_lwu + 35 * input.is_ld

/-- Semantic contract, composed from the sub-circuits' `Spec`s. The `AddressOperation` address identity,
the `MemoryAccess` timestamp monotonicity (a read), the `ITypeReaderImmutable` adapter facts (op_a/op_b
reads + the `op_a_0` read-zeroing — the loaded word is discarded), the seven selector binaries, the
`is_real`-binary fact, the three per-width alignment equations, and the two `op_a_0` forcing gates. -/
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
  Readers.ITypeReaderImmutable.Spec
    ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
      input.state.pc, opcodeVal input⟩ ∧
  (input.is_lb = 0 ∨ input.is_lb = 1) ∧ (input.is_lbu = 0 ∨ input.is_lbu = 1) ∧
  (input.is_lh = 0 ∨ input.is_lh = 1) ∧ (input.is_lhu = 0 ∨ input.is_lhu = 1) ∧
  (input.is_lw = 0 ∨ input.is_lw = 1) ∧ (input.is_lwu = 0 ∨ input.is_lwu = 1) ∧
  (input.is_ld = 0 ∨ input.is_ld = 1) ∧
  (isReal input = 0 ∨ isReal input = 1) ∧
  input.is_ld * input.offset_bit[2] = 0 ∧
  (input.is_lw + input.is_lwu + input.is_ld) * input.offset_bit[1] = 0 ∧
  (input.is_lh + input.is_lhu + input.is_lw + input.is_lwu + input.is_ld) * input.offset_bit[0] = 0 ∧
  isReal input * (input.adapter.op_a_0 - 1) = 0 ∧
  (isReal input - 1) * input.adapter.op_a_0 = 0

/-- The register/immediate operands and RAM word are genuine 64-bit values. Address validity,
non-reservation, and exact offset decomposition follow from `AddressOperation`; per-width alignment
is enforced by this chip's own selector-gated constraints. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_imm ∧
    Word.isU64 input.memory_access.prev_value

/-- Prover-side row well-formedness: operand `isU64`s + address facts + selector binaries + alignment
equations + the `op_a_0` forcing facts + the reader/CPUState/MemoryAccess `Spec`s. -/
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
    (input.is_lh = 0 ∨ input.is_lh = 1) ∧ (input.is_lhu = 0 ∨ input.is_lhu = 1) ∧
    (input.is_lw = 0 ∨ input.is_lw = 1) ∧ (input.is_lwu = 0 ∨ input.is_lwu = 1) ∧
    (input.is_ld = 0 ∨ input.is_ld = 1) ∧
    (isReal input = 0 ∨ isReal input = 1) ∧
    input.is_ld * input.offset_bit[2] = 0 ∧
    (input.is_lw + input.is_lwu + input.is_ld) * input.offset_bit[1] = 0 ∧
    (input.is_lh + input.is_lhu + input.is_lw + input.is_lwu + input.is_ld) * input.offset_bit[0] = 0 ∧
    isReal input * (input.adapter.op_a_0 - 1) = 0 ∧
    (isReal input - 1) * input.adapter.op_a_0 = 0 ∧
    Readers.CPUState.Spec
      (Readers.CPUState.sequential input.state (isReal input)) ∧
    Readers.MemoryAccess.Spec
      ⟨input.memory_access, input.state.clk_high, input.state.clkLow, 0, 0, 0,
        input.memory_access.prev_value, isReal input⟩ ∧
    Readers.ITypeReaderImmutable.Spec
      ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
        input.state.pc, opcodeVal input⟩

end SP1Clean.LoadX0Chip
