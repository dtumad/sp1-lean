module

public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Circuits.Types.ShiftLeftChip
public import SP1Clean.Semantics.ISA.RV64

/-! # Shift-left instruction semantics

On active rows, the selected SLL or SLLW variant computes the RV64 result. Reader,
clock, and binary-selector obligations are enforced by the circuit and used by its
trace-level contracts; they are not restated in this result specification.
-/

@[expose] public section

namespace SP1Clean.ShiftLeftChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The selected RV64 shift-left result; padding has no result obligation. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sll = 1 →
      Word.toBitVec64 cols.a = RV64.sll (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val)) ∧
    (cols.is_sllw = 1 →
      Word.toBitVec64 cols.a = RV64.sllw (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The input register values are bounded 64-bit words. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val

-- `Assumptions` (the operand `isU64`/register-readback contract) lives in `Defs` so the per-op
-- `Soundness/<Op>.lean` split files can import it without a cycle through `Formal`.

/-- Honest-row obligations: word ranges, binary opcode selectors and activity, immediate
consistency, CPU clock bounds and register-access timestamps. Hints are unused. -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_hint : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧
  Word.isU64 input.adapter.op_c_memory.prev_value ∧
  -- The ALU reader requires a canonical prior destination value on active rows.
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.isSll = 0 ∨ input.isSll = 1) ∧ (input.isSllw = 0 ∨ input.isSllw = 1) ∧
  Readers.ALUTypeReader.ShiftWitnessAccess input.state input.adapter input.is_real

end SP1Clean.ShiftLeftChip
