module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.ALUTypeReader
public import SP1Clean.Circuits.Types.AddSub
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Operations
public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Semantics.ISA.RV64

/-! # Addw row and contract

ADDW sign extends the low 32 bits of the sum of two source registers.
-/

@[expose] public section

open Clean

namespace SP1Clean.AddwChip

/-- Native ADDW-chip row. The arithmetic block witnesses two low limbs and a shared sign-bit block. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Source operands and destination register access for this instruction. -/
  adapter : Circuits.Types.ALUTypeReader F
  /-- Low 32 bits of the sum and its sign-extension witness. -/
  addw_operation : AddwOperation.Columns F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The `is_real` selector and the threaded reader column blocks `state`/`adapter` (ADDW's adapter is the
immediate-capable `ALUTypeReader`, unlike SUBW's `RTypeReader`). The
`rs1`/`rs2` operands are projected from the adapter register slots — see `Inputs.op_b_val` below. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ALUTypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- The `rs1`/`rs2` source operands = the register reads on the adapter's `op_b`/`op_c` memory slots (the
Memory-bus values, `op_b_memory.prev_value`/`op_c_memory.prev_value`). ADDW is register-register
(`imm_c = 0`), so `op_c_val` is the `rs2` read — projected rather than carried as a separate committed
column (cf. `SubwChip`/`AddChip`). `@[reducible]` so proofs see through to the adapter slots. -/
@[reducible] def Inputs.op_b_val {F} (i : Inputs F) : Word F := i.adapter.op_b_memory.prev_value

/-- Second operand from the adapter, which copies the immediate on immediate rows. -/
@[reducible] def Inputs.op_c_val {F} (i : Inputs F) : Word F := i.adapter.op_c_memory.prev_value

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
         addw_operation := Eval.eval env cols.addw_operation } : Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The RV64 `ADDW` function equals the gadget's `signExtend 64 (setWidth 32 (rs1 + rs2))` form:
both truncate the operands to 32 bits, add, and sign-extend the low 32 bits to 64. -/
lemma rv64_addw_eq (x y : BitVec 64) :
    RV64.addw x y = (BitVec.setWidth 32 (y + x)).signExtend 64 := by
  simp only [RV64.addw, BitVec.add_eq]
  congr 1
  exact (BitVec.setWidth_add y x (by omega)).symm

/-- The sign-extended W result word the reader writes for `rd`: the two low limbs `addw_operation.value`
plus the sign-fill `msb·0xFFFF` in the high two limbs (= the gadget's `AddwOperation.resultWord`). -/
def resultWord (cols : Columns (ZMod p)) : Word (ZMod p) :=
  #v[cols.addw_operation.value[0], cols.addw_operation.value[1],
     cols.addw_operation.msb.msb * 65535, cols.addw_operation.msb.msb * 65535]

/-- Semantic contract (inline for the **ALU** adapter, since ADDW's adapter is the immediate-capable
`ALUTypeReader`): the `ALUTypeReader` sub-`Spec` on the `state`/`adapter` blocks (opcode
`19`, `rd` write the sign-extended W result `resultWord`), the proven `is_real`-binary fact, and the
`is_real`-gated arithmetic meaning — on real rows the result word is the RV64 `ADDW` of the operands
(`RV64.addw op_c_val op_b_val` — the low-32 add sign-extended to 64). Vacuous on padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.ALUTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := 19,
      wv0 := (resultWord cols)[0], wv1 := (resultWord cols)[1],
      wv2 := (resultWord cols)[2], wv3 := (resultWord cols)[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 (resultWord cols)
      = RV64.addw (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- Only the `op_c` source `isU64` is assumed: `AddwOperation` has an **ungated** `isU64 a ∧ isU64 b`
precondition, and while `op_b`'s `isU64` is derived in soundness from the `ALUTypeReader` `is_real`-gated
memory read-prior pull (usable inside the `is_real = 1` branch where the operation result is needed),
`op_c`'s reader guarantee is gated by `is_real - imm_c`. On an immediate row that gate is off, so the
decoded immediate's `isU64` remains an explicit chip assumption (cf. `AddiChip`). -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_c_val

/-- Prover-side row well-formedness for both ADDW and ADDIW: operand `isU64`s, the op_a read-prior
`isU64`, `is_real` binary, `op_a_0 = 0`, and the exact ALU-row form invariant
`imm_c = 0 ∨ (is_real = 1 ∧ imm_c = 1)`. The latter admits real immediate rows while forcing padding
to the register-form zero convention. The four gated copy equations are the constructive evidence that
an immediate row's synthetic `op_c_memory.prev_value` is the committed immediate. The remaining clauses
are the CPUState clock bounds and the three timestamp `Spec`s (op_c gated by `is_real - imm_c`). -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val ∧
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  Readers.ALUTypeReader.WitnessAccess input.state input.adapter input.is_real

end SP1Clean.AddwChip
