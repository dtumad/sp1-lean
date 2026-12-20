module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Readers
public import SP1Clean.Proofs.Chips.LtChip.Formal

/-! # Lt instruction inputs

Two committed selectors encode the comparison and their sum gives the activity.
Register and immediate operands share the ALU reader contract. Both selectors and
operands are zero on padding.
-/

public section

open Clean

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
  refine ⟨?_, ?_, ?_, ?_, hf0, hf1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the `rs1` read, then the `op_c` block's committed value — a u64 in *either* row form
  · exact Word.isU64_ofNat _
  · exact aluTypeOpCCols_prev_value_isU64 e
  -- the value the `op_a` write displaces
  · exact fun _ => Word.isU64_ofNat _
  -- the row is real
  · exact Or.inr trivial
  -- `rd ≠ x0`, so the `op_a_0` zeroing flag is off
  · exact aluTypeReaderCols_op_a_0_eq_zero h.opA_ne_zero
  -- exact register/immediate row form, with padding excluded by this real-row builder
  · rcases aluTypeReaderCols_imm_c_bool (p := p) h.immC_bool with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ⟨trivial, h1⟩
  · exact aluTypeReaderCols_imm_copy (p := p) h.immC_bool
  -- the shared reader contracts: the state block, then the two unconditional register accesses
  · exact cpuState_spec e.clk e.pc h.clk_mod _ _ _
  · exact registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt
  · exact registerAccessCols_spec_opB h.clk_mod h.prevTsB_lt
  -- the `op_c` access: an ordinary register read or the vacuous immediate block
  · simp only [ALUTypeEvent.toLtInputs, aluTypeReaderCols_op_c_memory]
    exact aluTypeOpCCols_spec h.clk_mod h.immC_bool h.prevTsC_reg
  -- the decode bounds the Program-bus fetch carries
  · exact fun _ => ⟨aluTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩
  -- G1: the three pulled prior records' 24-bit access clocks
  · exact fun _ => ⟨registerAccessCols_prevLow_val_lt _ _ _,
      registerAccessCols_prevLow_val_lt _ _ _, aluTypeOpCCols_prevLow_val_lt e⟩

omit [Fact (2 ^ 24 < p)] in
/-- Zero selectors and operands satisfy the complete padding contract for any hint. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (ltPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hreal : (ltPaddingInputs (p := p)).is_real = 0 := by simp [ltPaddingInputs]
  simp only [ProverAssumptions, hreal]
  refine ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl trivial, Or.inl rfl, Or.inl rfl,
    rfl, Or.inl rfl, by simp [ltPaddingInputs, zeroALUTypeReaderCols],
    fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne, ?_,
    fun hr => absurd hr hne, fun hr => absurd hr hne⟩
  intro hr
  have h0 : (0 : ZMod p) = 1 := by rw [← sub_zero (0 : ZMod p)]; exact hr
  exact absurd h0 hne

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .lt) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toLtInputs
  padding := ltPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.LtChip
