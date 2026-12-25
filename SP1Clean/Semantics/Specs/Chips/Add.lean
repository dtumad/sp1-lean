module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.RTypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Semantics.ISA.RV64

/-! # Add row and contract

ADD writes the sum of two source registers.
-/

@[expose] public section

open Clean

namespace SP1Clean.AddChip

/-- Native Add-chip row. Arithmetic and reader blocks use shared native column types. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Source operands and destination register access for this instruction. -/
  adapter : Circuits.Types.RTypeReader F
  /-- Addition witness for the destination word. -/
  add_operation : Circuits.Types.AddOperation F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The `is_real` selector and the **threaded reader column blocks** `state`/`adapter` (the committed
CPUState + register-adapter columns the chip reads). The `rs1`/`rs2` source operands are **not** separate
committed columns — they are projected from the adapter's register slots (`op_b_val`/`op_c_val` below), so
the chip's operand is *definitionally* the value the Memory bus pins. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.RTypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- The `rs1` source operand = the register read on the `op_b` memory slot (the value the Memory bus pins,
`op_b_memory.prev_value`). Projecting it from the adapter — rather than carrying a redundant top-level
`op_b_val` column — makes the chip's operand definitionally the register-read value, so the Sail bridge's
`rs1` read is grounded by the Memory bus with no added equality constraint. `@[reducible]` so proofs that
manipulate the adapter slot see through it. -/
@[reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The `rs2` source operand = the register read on the `op_c` memory slot (`op_c_memory.prev_value`). -/
@[reducible] def Inputs.op_c_val {F} (i : Inputs F) : Word F := i.adapter.op_c_memory.prev_value

/-- Component-wise evaluation of Add's independent native input row.  This is a performance
boundary: consumers rewrite this lemma instead of asking unification to unfold the derived
`ProvableStruct` evaluator through the nested reader blocks. -/
theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_real := Eval.eval env input.is_real, state := Eval.eval env input.state,
         adapter := Eval.eval env input.adapter } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of Add's independent native output row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ is_real := Eval.eval env cols.is_real, state := Eval.eval env cols.state,
         adapter := Eval.eval env cols.adapter,
         add_operation := Eval.eval env cols.add_operation } : Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Semantic contract, composed from the sub-circuits' own `Spec`s. The three conjuncts: the
`RTypeReader` reader sub-`Spec` on the `state`/`adapter` blocks, the *proven* `is_real`-binary fact,
and the `is_real`-gated arithmetic meaning — on real rows the result column is the RV64 `ADD` of the
operands (`RV64.add op_c_val op_b_val = op_b_val + op_c_val`). Vacuous on padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.RTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := 0,
      wv0 := cols.add_operation.value[0], wv1 := cols.add_operation.value[1],
      wv2 := cols.add_operation.value[2], wv3 := cols.add_operation.value[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 cols.add_operation.value
      = RV64.add (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- No soundness-side assumption (Option B memory flip): the operand `isU64`s are now **derived** in
soundness from the `RTypeReader` reader sub-`Spec`'s memory read-prior pull guarantees, not assumed here —
which is what breaks the old reader-circularity. `is_real`-binary is likewise *proved* from the in-circuit
gate; only completeness needs the row well-formedness (see `ProverAssumptions`). -/
def Assumptions (_ : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := True

/-- Prover-side row well-formedness: operand `isU64`s (the prover still needs them to witness the
operation, and to discharge the `RegisterWrite` op_a write push's `isU64 value`), the op_a read-prior
`isU64` (for the reader's op_a memory pull completeness), `is_real` binary, `op_a_0 = 0`, and the
`is_real`-gated CPUState clock bounds + per-operand register-access timestamp bounds. -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val ∧
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  Readers.RTypeReader.WitnessAccess input.state input.adapter input.is_real

end SP1Clean.AddChip
