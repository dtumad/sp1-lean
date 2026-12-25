module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.RTypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Semantics.ISA.RV64

/-! # Subw row and contract

SUBW sign extends the low 32 bits of the register difference.
-/

@[expose] public section

open Clean

namespace SP1Clean.SubwChip

/-- Native SUBW-chip row. The arithmetic block witnesses two low limbs and a shared sign-bit block. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Source operands and destination register access for this instruction. -/
  adapter : Circuits.Types.RTypeReader F
  /-- Low 32 bits of the difference and its sign-extension witness. -/
  subw_operation : SubwOperation.Columns F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The `is_real` selector and the threaded reader column blocks `state`/`adapter` (as `SubChip`; SUBW's
adapter is the register `RTypeReader`). The `rs1`/`rs2` operands are projected — see `Inputs.op_b_val`. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.RTypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- The `rs1`/`rs2` source operands = the register reads on the adapter's `op_b`/`op_c` memory slots. -/
@[reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- The second source word read from the register adapter. -/
@[reducible] def Inputs.op_c_val {F} (i : Inputs F) : Word F := i.adapter.op_c_memory.prev_value

/-- Component-wise evaluation of SUBW's independent input row. -/
theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_real := Eval.eval env input.is_real, state := Eval.eval env input.state,
         adapter := Eval.eval env input.adapter } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ is_real := Eval.eval env cols.is_real, state := Eval.eval env cols.state,
         adapter := Eval.eval env cols.adapter,
         subw_operation := Eval.eval env cols.subw_operation } : Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The RV64 `SUBW` function equals the gadget's `signExtend 64 (setWidth 32 (rs1 - rs2))` form. -/
lemma rv64_subw_eq (x y : BitVec 64) :
    RV64.subw x y = (BitVec.setWidth 32 (y - x)).signExtend 64 := by
  simp only [RV64.subw, BitVec.sub_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  omega

/-- Semantic contract — the inlined R-type-with-readers contract (SUBW's opcode is `20`). The `op_a` write
value the reader carries is the **sign-extended** W result `[v0, v1, msb·65535, msb·65535]` (the gadget's
`SubwOperation.resultWord`), and the gated-arith conjunct is `toBitVec64 resultWord = RV64.subw op_c op_b`
(the low-32 subtract `rs1 - rs2` sign-extended; not commutative). Vacuous on padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.RTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := 20,
      wv0 := cols.subw_operation.value[0], wv1 := cols.subw_operation.value[1],
      wv2 := cols.subw_operation.msb.msb * 65535, wv3 := cols.subw_operation.msb.msb * 65535 } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 #v[cols.subw_operation.value[0], cols.subw_operation.value[1],
        cols.subw_operation.msb.msb * 65535, cols.subw_operation.msb.msb * 65535]
      = RV64.subw (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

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

end SP1Clean.SubwChip
