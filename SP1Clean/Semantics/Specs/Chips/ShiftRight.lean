module

public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Circuits.Types.ShiftRightChip
public import SP1Clean.Semantics.ISA.RV64

/-! # Shift-right instruction semantics

On active rows, the selected SRL, SRA, SRLW, or SRAW variant computes the RV64 result.
Reader, clock, and binary-selector obligations belong to the circuit contracts.
-/

@[expose] public section

namespace SP1Clean.ShiftRightChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The selected RV64 shift-right result; padding has no result obligation. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  let rs1 := input.adapter.op_b_memory.prev_value
  let rs2 := input.adapter.op_c_memory.prev_value
  input.is_real = 1 →
    (cols.is_srl = 1 →
      Word.toBitVec64 cols.a = RV64.srl (Word.toBitVec64 rs2) (Word.toBitVec64 rs1)) ∧
    (cols.is_sra = 1 →
      Word.toBitVec64 cols.a = RV64.sra (Word.toBitVec64 rs2) (Word.toBitVec64 rs1)) ∧
    (cols.is_srlw = 1 →
      Word.toBitVec64 cols.a = RV64.srlw (Word.toBitVec64 rs2) (Word.toBitVec64 rs1)) ∧
    (cols.is_sraw = 1 →
      Word.toBitVec64 cols.a = RV64.sraw (Word.toBitVec64 rs2) (Word.toBitVec64 rs1))

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The input register values are bounded 64-bit words. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.adapter.op_b_memory.prev_value ∧ Word.isU64 input.adapter.op_c_memory.prev_value

-- `Assumptions` (the soundness operand-`isU64` contract) lives in `Defs` so the per-op
-- `Soundness/<Op>.lean` split files can import it without a cycle through `Formal`.

/-- Prover-side row well-formedness: the register-read `isU64`s, the `is_real` binary selector, the
four binary selector inputs (their sum is `is_real`), `op_a_0 = 0`, the
immediate-`c` machinery (verbatim `ALUTypeReader.Spec` conjuncts), the CPUState clock bounds, and the
three register-access timestamp `Spec`s (op_c gated `is_real - imm_c`). -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_hint : ProverHint (ZMod p)) : Prop :=
  let f := #v[input.isSrl, input.isSra, input.isSrlw, input.isSraw]
  Word.isU64 input.adapter.op_b_memory.prev_value ∧
  Word.isU64 input.adapter.op_c_memory.prev_value ∧
  -- The ALUTypeReader contract bounds the prior value of operand A.
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (f[0] = 0 ∨ f[0] = 1) ∧ (f[1] = 0 ∨ f[1] = 1) ∧
  (f[2] = 0 ∨ f[2] = 1) ∧ (f[3] = 0 ∨ f[3] = 1) ∧
  Readers.ALUTypeReader.ShiftWitnessAccess input.state input.adapter input.is_real

end SP1Clean.ShiftRightChip
