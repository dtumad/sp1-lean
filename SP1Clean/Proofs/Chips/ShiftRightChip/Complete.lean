module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.ShiftRightChip.Formal

/-! # ShiftRight instruction inputs

The event opcode supplies the SRL, SRA, SRLW and SRAW selectors. Register and
immediate operands share the ALU adapter contract. Padding sets the selectors and
operands to zero.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The four variant selectors of a `ShiftRight` row, in the chip's own column order (`is_srl`,
`is_sra`, `is_srlw`, `is_sraw`), read off the executor's opcode discriminant
(`Opcode::{SRL, SRA, SRLW, SRAW} = 7, 8, 22, 23`). The row's fifth witnessed flag `is_w_imm` is
*derived* in-circuit, not a hint entry. -/
@[expose] def shiftRightFlags (opcode : ℕ) : Vector (ZMod p) 4 :=
  #v[if opcode = 7 then 1 else 0, if opcode = 8 then 1 else 0,
     if opcode = 22 then 1 else 0, if opcode = 23 then 1 else 0]

/-- The `ShiftRight` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def ALUTypeEvent.toShiftRightInputs (e : ALUTypeEvent) : ShiftRightChip.Inputs (ZMod p) where
  state := cpuStateCols e.clk e.pc
  adapter := aluTypeReaderCols e
  isSrl := (shiftRightFlags e.opcode)[0]
  isSra := (shiftRightFlags e.opcode)[1]
  isSrlw := (shiftRightFlags e.opcode)[2]
  isSraw := (shiftRightFlags e.opcode)[3]

private lemma ALUTypeEvent.toShiftRightInputs_adapter (e : ALUTypeEvent) :
    (e.toShiftRightInputs (p := p)).adapter = aluTypeReaderCols e := rfl

/-- The `ShiftRight` chip's padding row: every column zero, `is_real = 0` (so `imm_c = 0`, which the
ungated `(is_real - 1) * imm_c = 0` conjunct needs). -/
@[expose] def shiftRightPaddingInputs : ShiftRightChip.Inputs (ZMod p) where
  state := zeroCPUStateCols
  adapter := zeroALUTypeReaderCols
  isSrl := 0
  isSra := 0
  isSrlw := 0
  isSraw := 0

variable [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- **The flags of a real `ShiftRight` row are one-hot, and their sum is `1`.** -/
lemma shiftRightFlags_spec {e : ALUTypeEvent} (hop : e.IsShiftRight) :
    ((shiftRightFlags (p := p) e.opcode)[0] = 0 ∨ (shiftRightFlags (p := p) e.opcode)[0] = 1) ∧
    ((shiftRightFlags (p := p) e.opcode)[1] = 0 ∨ (shiftRightFlags (p := p) e.opcode)[1] = 1) ∧
    ((shiftRightFlags (p := p) e.opcode)[2] = 0 ∨ (shiftRightFlags (p := p) e.opcode)[2] = 1) ∧
    ((shiftRightFlags (p := p) e.opcode)[3] = 0 ∨ (shiftRightFlags (p := p) e.opcode)[3] = 1) ∧
    (shiftRightFlags (p := p) e.opcode)[0] + (shiftRightFlags (p := p) e.opcode)[1]
      + (shiftRightFlags (p := p) e.opcode)[2] + (shiftRightFlags (p := p) e.opcode)[3] = 1 := by
  obtain h | h | h | h := hop <;> simp [shiftRightFlags, h]

end SP1Clean.TraceGen

namespace SP1Clean.ShiftRightChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed `ShiftRight` trace event builds a row the honest prover can complete, for arbitrary data and hints.** Every conjunct of `ShiftRightChip.ProverAssumptions` follows from
`ALUTypeEvent.WellFormed` and the routing condition `hop : e.IsShiftRight`; both register and
immediate operand forms are admitted.
-/
theorem proverAssumptions_of_event {e : ALUTypeEvent} (h : e.WellFormed) (hop : e.IsShiftRight)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toShiftRightInputs (p := p)) data hint := by
  obtain ⟨hf0, hf1, hf2, hf3, hsum⟩ := shiftRightFlags_spec (p := p) hop
  have hreal : (e.toShiftRightInputs (p := p)).is_real = 1 := hsum
  simp only [ProverAssumptions, hreal]
  exact ⟨Word.isU64_ofNat _, aluTypeOpCCols_prev_value_isU64 e, fun _ => Word.isU64_ofNat _,
    Or.inr trivial, hf0, hf1, hf2, hf3, h.witnessAccess.shift (Or.inr rfl)⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract**, for any hint: all four selectors are zero,
and the `imm_c` conjuncts hold because a zero row's
`imm_c` is `0`. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (shiftRightPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hreal : (shiftRightPaddingInputs (p := p)).is_real = 0 := by simp [shiftRightPaddingInputs]
  simp only [ProverAssumptions, hreal]
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    Or.inl rfl, (Readers.ALUTypeReader.WitnessAccess.padding rfl rfl).shift (Or.inl rfl)⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .shiftRight) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toShiftRightInputs
  padding := shiftRightPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.ShiftRightChip
