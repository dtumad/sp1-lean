module

public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Circuits.Types.BitwiseChip
public import SP1Clean.Semantics.Specs.Bitwise
public import SP1Clean.Semantics.ISA.RV64

/-! # Bitwise instruction semantics

The contract states the selected RV64 AND, OR or XOR result and the selector obligations.
Byte witnesses and circuit implementation proofs remain outside this semantic boundary.
-/

@[expose] public section

namespace SP1Clean.BitwiseChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The reassembled bitwise result word the reader writes for `rd`: the eight result bytes packed into
four 16-bit limbs (`BitwiseU16Operation.resultWord`). -/
def resultWord (cols : Columns (ZMod p)) : Word (ZMod p) :=
  BitwiseU16Operation.resultWord cols.bitwise_operation.bitwise_operation.result

/-- Binary activity, the selected RV64 result and mutually exclusive boolean selectors.
Activity is the selector sum. Arithmetic is gated on active rows; the selector obligations
remain explicit on padding. Cross-row channel guarantees belong to the assembled trace. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    (cols.is_and = 1 →
      Word.toBitVec64 (resultWord cols)
        = RV64.and (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val)) ∧
    (cols.is_or = 1 →
      Word.toBitVec64 (resultWord cols)
        = RV64.or (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val)) ∧
    (cols.is_xor = 1 →
      Word.toBitVec64 (resultWord cols)
        = RV64.xor (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))) ∧
  ((cols.is_and = 0 ∨ cols.is_and = 1) ∧ (cols.is_or = 0 ∨ cols.is_or = 1) ∧
    (cols.is_xor = 0 ∨ cols.is_xor = 1) ∧
    (cols.is_and = 1 → cols.is_xor = 0 ∧ cols.is_or = 0) ∧
    (cols.is_or = 1 → cols.is_xor = 0 ∧ cols.is_and = 0) ∧
    (cols.is_xor = 1 → cols.is_or = 0 ∧ cols.is_and = 0))

/-- Byte-channel guarantees establish operand ranges; the chip needs no caller precondition. -/
def Assumptions (_input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := True

/-- Honest bounded operands, boolean selectors/activity, register or immediate row form,
CPU clock bounds and prior-access timestamps. No external selector hint is needed. -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_hint : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val ∧
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.isXor = 0 ∨ input.isXor = 1) ∧
  (input.isOr = 0 ∨ input.isOr = 1) ∧
  (input.isAnd = 0 ∨ input.isAnd = 1) ∧
  Readers.ALUTypeReader.WitnessAccess input.state input.adapter input.is_real

end SP1Clean.BitwiseChip
