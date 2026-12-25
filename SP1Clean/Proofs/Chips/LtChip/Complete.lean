module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.LtChip.Formal

/-! # Lt instruction inputs

Two committed selectors encode the comparison and their sum gives the activity.
Register and immediate operands share the ALU reader contract. Both selectors and
operands are zero on padding.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The SLT/SLTU selectors determined by the executor's opcode (9 or 10). -/
@[expose] def ltFlags (opcode : ℕ) : Vector (ZMod p) 2 :=
  #v[if opcode = 9 then 1 else 0, if opcode = 10 then 1 else 0]

/-- Reader columns and selectors determined by one event's opcode. -/
@[expose] def ALUTypeEvent.toLtInputs (e : ALUTypeEvent) : LtChip.Inputs (ZMod p) where
  state := cpuStateCols e.clk e.pc
  adapter := aluTypeReaderCols e
  isSlt := (ltFlags e.opcode)[0]
  isSltu := (ltFlags e.opcode)[1]

/-- SP1's all-zero inactive Lt input. -/
@[expose] def ltPaddingInputs : LtChip.Inputs (ZMod p) where
  state := zeroCPUStateCols
  adapter := zeroALUTypeReaderCols
  isSlt := 0
  isSltu := 0

variable [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- A routed Lt event supplies boolean selectors with sum one. -/
lemma ltFlags_spec {e : ALUTypeEvent} (hop : e.IsLt) :
    ((ltFlags (p := p) e.opcode)[0] = 0 ∨ (ltFlags (p := p) e.opcode)[0] = 1) ∧
    ((ltFlags (p := p) e.opcode)[1] = 0 ∨ (ltFlags (p := p) e.opcode)[1] = 1) ∧
    (ltFlags (p := p) e.opcode)[0] + (ltFlags (p := p) e.opcode)[1] = 1 := by
  obtain h | h := hop <;> simp [ltFlags, h]

end SP1Clean.TraceGen

namespace SP1Clean.LtChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- A routed, well-formed event satisfies the prover contract for arbitrary data and hints. -/
theorem proverAssumptions_of_event {e : ALUTypeEvent} (h : e.WellFormed) (hop : e.IsLt)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toLtInputs (p := p)) data hint := by
  obtain ⟨hf0, hf1, hsum⟩ := ltFlags_spec (p := p) hop
  have hreal : (e.toLtInputs (p := p)).is_real = 1 := hsum
  simp only [ProverAssumptions, hreal]
  exact ⟨Word.isU64_ofNat _, aluTypeOpCCols_prev_value_isU64 e, fun _ => Word.isU64_ofNat _,
    Or.inr trivial, hf0, hf1, h.witnessAccess⟩

omit [Fact (2 ^ 24 < p)] in
/-- Zero selectors and operands satisfy the complete padding contract for any hint. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (ltPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hreal : (ltPaddingInputs (p := p)).is_real = 0 := by simp [ltPaddingInputs]
  simp only [ProverAssumptions, hreal]
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl trivial, Or.inl rfl, Or.inl rfl,
    Readers.ALUTypeReader.WitnessAccess.padding rfl rfl⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .lt) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toLtInputs
  padding := ltPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.LtChip
