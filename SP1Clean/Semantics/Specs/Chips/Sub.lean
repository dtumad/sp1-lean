module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.RTypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Semantics.ISA.RV64

/-! # Sub row and contract

SUB subtracts the second source register from the first.
-/

@[expose] public section

open Clean

namespace SP1Clean.SubChip

/-- Native Sub-chip row. Arithmetic and reader blocks use shared native column types. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Source operands and destination register access for this instruction. -/
  adapter : Circuits.Types.RTypeReader F
  /-- Subtraction witness for the destination word. -/
  sub_operation : SubOperation.Columns F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The `is_real` selector and the threaded reader column blocks `state`/`adapter` (as `AddChip`). The
`rs1`/`rs2` operands are projected from the adapter register slots — see `Inputs.op_b_val` below. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.RTypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- The `rs1`/`rs2` source operands = the register reads on the adapter's `op_b`/`op_c` memory slots (the
Memory-bus values), projected rather than carried as separate committed columns (see `AddChip`). -/
@[reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The second source word read from the register adapter. -/
@[reducible] def Inputs.op_c_val {F} (i : Inputs F) : Word F := i.adapter.op_c_memory.prev_value

/-- Component-wise evaluation of Sub's independent native input row. -/
theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_real := Eval.eval env input.is_real, state := Eval.eval env input.state,
         adapter := Eval.eval env input.adapter } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Semantic contract, mirroring `AddChip` (the same three conjuncts, one `RTypeReader` sub-`Spec`).
The third conjunct: on real rows the result column is the RV64 `SUB` of the operands
(`RV64.sub op_c_val op_b_val = op_b_val - op_c_val`, the fixed `rs1 - rs2`
order — `SUB` is not commutative). -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.RTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := 2,
      wv0 := cols.sub_operation.value[0], wv1 := cols.sub_operation.value[1],
      wv2 := cols.sub_operation.value[2], wv3 := cols.sub_operation.value[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 cols.sub_operation.value
      = RV64.sub (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- No soundness-side assumption (Option B memory flip): operand `isU64`s are derived in soundness from the
`RTypeReader` memory read-prior pulls, not assumed (mirrors `AddChip`). -/
def Assumptions (_ : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := True

/-- Prover-side row well-formedness: operand `isU64`s (still needed by the prover for the operation +
`RegisterWrite` op_a write), the op_a read-prior `isU64`, `is_real` binary, `op_a_0 = 0`, and the
`is_real`-gated CPUState clock bounds + per-operand timestamp bounds. -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val ∧
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  Readers.RTypeReader.WitnessAccess input.state input.adapter input.is_real

end SP1Clean.SubChip
