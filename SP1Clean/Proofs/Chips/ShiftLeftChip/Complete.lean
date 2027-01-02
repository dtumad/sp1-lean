module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.ShiftLeftChip.Formal

/-! # ShiftLeft instruction inputs

The event opcode supplies the SLL and SLLW selectors. Register and immediate
operands share the ALU adapter contract. Padding sets both selectors and operands
to zero.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The two variant selectors of a `ShiftLeft` row, in the chip's own column order (`is_sll`,
`is_sllw`), read off the executor's opcode discriminant (`Opcode::{SLL, SLLW} = 6, 21`). The row's
third witnessed flag `is_sllw_imm` is *derived* in-circuit as `is_sllw · imm_c`, not a hint entry. -/
@[expose] def shiftLeftFlags (opcode : ℕ) : Vector (ZMod p) 2 :=
  #v[if opcode = 6 then 1 else 0, if opcode = 21 then 1 else 0]

/-- The `ShiftLeft` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def ALUTypeEvent.toShiftLeftInputs (e : ALUTypeEvent) : ShiftLeftChip.Inputs (ZMod p) where
  state := cpuStateCols e.clk e.pc
  adapter := aluTypeReaderCols e
  isSll := (shiftLeftFlags e.opcode)[0]
  isSllw := (shiftLeftFlags e.opcode)[1]

private lemma ALUTypeEvent.toShiftLeftInputs_adapter (e : ALUTypeEvent) :
    (e.toShiftLeftInputs (p := p)).adapter = aluTypeReaderCols e := rfl

/-- The `ShiftLeft` chip's padding row: every column zero, `is_real = 0` (so `imm_c = 0`, which the
ungated `(is_real - 1) * imm_c = 0` conjunct needs). -/
@[expose] def shiftLeftPaddingInputs : ShiftLeftChip.Inputs (ZMod p) where
  state := zeroCPUStateCols
  adapter := zeroALUTypeReaderCols
  isSll := 0
  isSllw := 0

variable [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- **The flags of a real `ShiftLeft` row are one-hot, and their sum is `1`.** -/
lemma shiftLeftFlags_spec {e : ALUTypeEvent} (hop : e.IsShiftLeft) :
    ((shiftLeftFlags (p := p) e.opcode)[0] = 0 ∨ (shiftLeftFlags (p := p) e.opcode)[0] = 1) ∧
    ((shiftLeftFlags (p := p) e.opcode)[1] = 0 ∨ (shiftLeftFlags (p := p) e.opcode)[1] = 1) ∧
    (shiftLeftFlags (p := p) e.opcode)[0] + (shiftLeftFlags (p := p) e.opcode)[1] = 1 := by
  obtain h | h := hop <;> simp [shiftLeftFlags, h]

end SP1Clean.TraceGen

namespace SP1Clean.ShiftLeftChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed `ShiftLeft` trace event builds a row the honest prover can complete, for arbitrary data and hints.** Every conjunct of `ShiftLeftChip.ProverAssumptions` follows from
`ALUTypeEvent.WellFormed` and the routing condition `hop : e.IsShiftLeft`; both register and
immediate operand forms are admitted.
-/
theorem proverAssumptions_of_event {e : ALUTypeEvent} (h : e.WellFormed) (hop : e.IsShiftLeft)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toShiftLeftInputs (p := p)) data hint := by
  obtain ⟨hf0, hf1, hsum⟩ := shiftLeftFlags_spec (p := p) hop
  have hreal : (e.toShiftLeftInputs (p := p)).is_real = 1 := hsum
  simp only [ProverAssumptions, hreal]
  exact ⟨Word.isU64_ofNat _, aluTypeOpCCols_prev_value_isU64 e, fun _ => Word.isU64_ofNat _,
    Or.inr trivial, hf0, hf1, h.witnessAccess.shift (Or.inr rfl)⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract**, for any hint: both selectors are zero,
and the `imm_c` conjuncts hold because a zero row's
`imm_c` is `0`. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (shiftLeftPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hreal : (shiftLeftPaddingInputs (p := p)).is_real = 0 := by simp [shiftLeftPaddingInputs]
  simp only [ProverAssumptions, hreal]
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl trivial, Or.inl rfl, Or.inl rfl,
    (Readers.ALUTypeReader.WitnessAccess.padding rfl rfl).shift (Or.inl rfl)⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .shiftLeft) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toShiftLeftInputs
  padding := shiftLeftPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.ShiftLeftChip
