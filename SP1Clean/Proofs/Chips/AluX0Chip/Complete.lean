module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Readers
public import SP1Clean.Proofs.Chips.AluX0Chip.Formal

/-! # AluX0 instruction inputs

`ALUTypeEvent.WellFormedX0` routes ALU results discarded at `x0`. The immutable
adapter checks that `x0` reads as zero. A single committed opcode below 29 selects
the ALU operation.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `AluX0` chip's committed input row for one event — a **real** row (`is_real = 1`). The
committed `opcode` column is the event's own executor discriminant; the two block fields are the
shared builders. (Defined here rather than in `Inputs.lean` because `AluX0Chip.Inputs` is
Native-resident — the "Spec homing" layering exception `docs/architecture.md` records, and the same
reason `MemoryEvent.toLoadX0Inputs` sits in `LoadX0Chip/Complete.lean`.) -/
@[expose] def ALUTypeEvent.toAluX0Inputs (e : ALUTypeEvent) : AluX0Chip.Inputs (ZMod p) where
  state := cpuStateCols e.clk e.pc
  adapter := aluTypeReaderCols e
  opcode := ((e.opcode : ℕ) : ZMod p)
  is_real := 1

private lemma ALUTypeEvent.toAluX0Inputs_opcode (e : ALUTypeEvent) :
    (e.toAluX0Inputs (p := p)).opcode = ((e.opcode : ℕ) : ZMod p) := rfl

/-- The `AluX0` chip's padding row: every column zero, `is_real = 0`. -/
@[expose] def aluX0PaddingInputs : AluX0Chip.Inputs (ZMod p) where
  state := zeroCPUStateCols
  adapter := zeroALUTypeReaderCols
  opcode := 0
  is_real := 0

end SP1Clean.TraceGen

namespace SP1Clean.AluX0Chip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed `x0`-destination ALU event builds a row the honest prover can complete.** Every
conjunct of `AluX0Chip.ProverAssumptions` at the built input row follows from
`ALUTypeEvent.WellFormedX0`, with no residual side condition.

The `data` and `hint` are arbitrary: `AluX0`'s prover contract reads neither — it has no witness
payload at all.
-/
theorem proverAssumptions_of_event {e : ALUTypeEvent} (h : e.WellFormedX0)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toAluX0Inputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  have hA : e.opA = 0 := h.opA_eq_zero
  have hop : e.opcode < 29 := h.opcode_lt
  -- `rd = x0`, so the `op_a_0` flag is **on** — the inverse of every other ALU chip
  have hone : (aluTypeReaderCols (p := p) e).op_a_0 = 1 :=
    aluTypeReaderCols_op_a_0_eq_one h.opA_eq_zero
  refine ⟨Or.inr rfl, ?_, ?_, cpuState_spec e.clk e.pc h.clk_mod _ _ _, ?_, ?_⟩
  -- the two `op_a_0` forcing gates: on a real row the flag is `1`, off padding it is `0`
  · rw [show (e.toAluX0Inputs (p := p)).adapter.op_a_0 = (aluTypeReaderCols (p := p) e).op_a_0 from
      rfl, hone, sub_self, mul_zero]
  · rw [show isReal (e.toAluX0Inputs (p := p)) = 1 from rfl, sub_self, zero_mul]
  -- the immutable ALU adapter's whole contract, from the event's execution facts
  · exact aluTypeReaderImmutable_spec h.clk_mod (by omega) (fun _ => h.prevA_eq_zero) h.immC_bool
      h.prevTsA_lt h.prevTsB_lt h.prevTsC_reg _ _ _
  -- the dynamic opcode is an ALU opcode — the LTU byte pull's witness
  · intro _
    rw [ALUTypeEvent.toAluX0Inputs_opcode, ZMod.val_natCast_of_lt (by omega)]
    exact h.opcode_lt

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract.** `is_real = 0` makes every gated conjunct
vacuous — including both `op_a_0` forcing gates, which on a zero row read `0 · (0 - 1)` and
`(0 - 1) · 0`. Nothing survives ungated. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (aluX0PaddingInputs (p := p)) data hint := by
  refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [aluX0PaddingInputs, isReal, Circuits.Types.CPUState.clkLow, zeroALUTypeReaderCols, zeroAccessCols,
      zeroCPUStateCols, Readers.CPUState.sequential, Readers.CPUState.Spec,
      Readers.ALUTypeReaderImmutable.Spec,
      Readers.RegisterAccessCols.Spec, Readers.RegisterAccessTimestamp.Spec]

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .aluX0) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toAluX0Inputs
  padding := aluX0PaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid
  padding_valid := proverAssumptions_padding

end SP1Clean.AluX0Chip
