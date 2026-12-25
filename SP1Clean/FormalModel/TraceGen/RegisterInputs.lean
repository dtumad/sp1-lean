module

public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.FormalModel.TraceGen.Readers

/-! # Register accesses for a decoded instruction

The same state, register adapter and prior timestamps serve every sequential
instruction with that operand format. The individual compilers supply the
opcode selectors and the arithmetic operands.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- The R-type builder reads both sources and writes a nonzero destination. -/
theorem RTypeEvent.WellFormed.witnessAccess {e : RTypeEvent} (h : e.WellFormed) :
    Readers.RTypeReader.WitnessAccess (cpuStateCols (p := p) e.clk e.pc) (rTypeReaderCols e) 1 := by
  refine ⟨rTypeReaderCols_op_a_0_eq_zero h.opA_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cpuState_spec e.clk e.pc h.clk_mod _ _ _
  · exact registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt
  · exact registerAccessCols_spec_opB h.clk_mod h.prevTsB_lt
  · exact registerAccessCols_spec_opC h.clk_mod h.prevTsC_lt
  · exact fun _ => ⟨rTypeReaderCols_op_a_val_lt h.opA_lt, cpuStateCols_pc_val_lt e.clk e.pc⟩
  · exact fun _ => ⟨registerAccessCols_prevLow_val_lt _ _ _,
      registerAccessCols_prevLow_val_lt _ _ _, registerAccessCols_prevLow_val_lt _ _ _⟩

/-- The ALU builder copies immediate data and only reads C on a register row. -/
theorem ALUTypeEvent.WellFormed.witnessAccess {e : ALUTypeEvent} (h : e.WellFormed) :
    Readers.ALUTypeReader.WitnessAccess (cpuStateCols (p := p) e.clk e.pc) (aluTypeReaderCols e) 1 := by
  refine ⟨aluTypeReaderCols_op_a_0_eq_zero h.opA_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases aluTypeReaderCols_imm_c_bool (p := p) h.immC_bool with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ⟨rfl, h1⟩
  · exact aluTypeReaderCols_imm_copy h.immC_bool
  · exact cpuState_spec e.clk e.pc h.clk_mod _ _ _
  · exact registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt
  · exact registerAccessCols_spec_opB h.clk_mod h.prevTsB_lt
  · rw [aluTypeReaderCols_op_c_memory]
    exact aluTypeOpCCols_spec h.clk_mod h.immC_bool h.prevTsC_reg
  · exact fun _ => ⟨aluTypeReaderCols_op_a_val_lt h.opA_lt, cpuStateCols_pc_val_lt e.clk e.pc⟩
  · exact fun _ => ⟨registerAccessCols_prevLow_val_lt _ _ _,
      registerAccessCols_prevLow_val_lt _ _ _, aluTypeOpCCols_prevLow_val_lt e⟩

end SP1Clean.TraceGen
