module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.ITypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.Semantics.ISA.RV64

/-! # Addi row and contract

ADDI adds the sign-extended immediate to the first source register.
-/

@[expose] public section

open Clean

namespace SP1Clean.AddiChip

/-- Native Addi-chip row. Arithmetic and reader blocks use shared native column types. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Source and destination register accesses and the immediate addend. -/
  adapter : Circuits.Types.ITypeReader F
  /-- Addition witness for the destination word. -/
  add_operation : Circuits.Types.AddOperation F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The `is_real` selector and the **threaded reader column blocks** `state`/`adapter` (the latter an
**I-type** `Circuits.Types.ITypeReader` carrying the immediate). The `rs1` source operand and the immediate
are **not** separate committed columns — they are projected from the adapter (`op_b_val`/`op_c_val`
below), so the chip's operands are *definitionally* the values the reader pins. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- The `rs1` source operand = the register read on the `op_b` memory slot (the value the Memory bus pins,
`op_b_memory.prev_value`). Projecting it from the adapter — rather than carrying a redundant top-level
`op_b_val` column — makes the chip's operand definitionally the register-read value. `@[reducible]` so
proofs that manipulate the adapter slot see through it. -/
@[reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The second summand = the **immediate** word `op_c_imm` (the I-type analogue of the `rs2` read; *not* a
register read). Projected from the adapter rather than carried as a separate committed column. -/
@[reducible] def Inputs.op_c_val {F} (i : Inputs F) : Word F := i.adapter.op_c_imm

/-- Component-wise evaluation of Addi's independent input row. -/
theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_real := Eval.eval env input.is_real, state := Eval.eval env input.state,
         adapter := Eval.eval env input.adapter } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of Addi's completed output row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ is_real := Eval.eval env cols.is_real, state := Eval.eval env cols.state,
         adapter := Eval.eval env cols.adapter,
         add_operation := Eval.eval env cols.add_operation } : Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Semantic contract, composed from the sub-circuits' own `Spec`s (inline because `Addi` reads the
**I-type** adapter): the `ITypeReader` sub-`Spec` on the `state`/`adapter`
blocks (gated by the `ADDI` opcode `1`, `wv* = add_operation.value`), the *proven* `is_real`-binary fact,
and the `is_real`-gated arithmetic meaning — on real rows the result column is the RV64 `ADD` of the
register operand and the immediate (`RV64.add op_c_val op_b_val = op_b_val + op_c_val`). Vacuous on
padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.ITypeReader.Spec
    { cols := input.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := input.state.clk_high,
      clk_low := input.state.clkLow,
      pc := input.state.pc, opcode := 1,
      wv0 := cols.add_operation.value[0], wv1 := cols.add_operation.value[1],
      wv2 := cols.add_operation.value[2], wv3 := cols.add_operation.value[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 cols.add_operation.value
      = RV64.add (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- Only the **immediate** `op_c` is assumed 64-bit (it is decoded, not on the memory bus); the register
source `op_b`'s `isU64` is *derived* in soundness from the `ITypeReader` memory read-prior pull (Option B
memory flip). -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_c_val

/-- Prover-side row well-formedness: operand `isU64`s, the op_a read-prior `isU64`, `is_real` binary,
`op_a_0 = 0`, CPUState clock bounds, and the two register-access timestamp bounds (op_a write `clk_low + 4`,
op_b read `clk_low + 3`; no op_c access — it is the immediate). -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val ∧
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  input.adapter.op_a_0 = 0 ∧
  Readers.CPUState.Spec (Readers.CPUState.sequential input.state input.is_real) ∧
  Readers.RegisterAccessCols.Spec
    ⟨input.adapter.op_a_memory, input.is_real, input.state.clkLow + 4⟩ ∧
  Readers.RegisterAccessCols.Spec
    ⟨input.adapter.op_b_memory, input.is_real, input.state.clkLow + 3⟩ ∧
  (input.is_real = 1 → input.adapter.op_a.val < 32 ∧
    input.state.pc[0].val < 2 ^ 16 ∧ input.state.pc[1].val < 2 ^ 16 ∧ input.state.pc[2].val < 2 ^ 16) ∧
  -- G1: the two pulled prior records' 24-bit access clocks (`Channels.MemoryMsg.ClkBound`, the clock
  -- half of the memory channel's `Guarantees`). A pull's completeness must exhibit the guarantee it
  -- consumes; in a real trace each prior access sits at a genuine `< 2^24` timestamp. Soundness does
  -- *not* assume these — they are derived there from the pulls themselves.
  (input.is_real = 1 →
    input.adapter.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
    input.adapter.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24)

end SP1Clean.AddiChip
