module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.AddwChip.Formal

/-! # Addw instruction inputs

The ALU adapter accepts both register ADDW and immediate ADDIW. The event's
`immC` flag selects the `op_c` access. The reader proof covers the register clock and
the immediate copy under their respective gates.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `Addw` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def ALUTypeEvent.toAddwInputs (e : ALUTypeEvent) : AddwChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := aluTypeReaderCols e

lemma ALUTypeEvent.toAddwInputs_adapter (e : ALUTypeEvent) :
    (e.toAddwInputs (p := p)).adapter = aluTypeReaderCols e := rfl

/-- The `Addw` chip's padding row: every column zero, `is_real = 0` (and `imm_c = 0`, the
register-row form the chip's `ProverAssumptions` asks for). -/
@[expose] def addwPaddingInputs : AddwChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroALUTypeReaderCols

end SP1Clean.TraceGen

namespace SP1Clean.AddwChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed ADDW/ADDIW trace event builds a row the honest prover can complete.** Every
conjunct of `AddwChip.ProverAssumptions` at the built input row follows from
`ALUTypeEvent.WellFormed`, with no residual side condition.

The `data` and `hint` are arbitrary: `Addw`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : ALUTypeEvent} (h : e.WellFormed)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toAddwInputs (p := p)) data hint := by
  exact ⟨Word.isU64_ofNat _, aluTypeOpCCols_prev_value_isU64 e, fun _ => Word.isU64_ofNat _,
    Or.inr rfl, h.witnessAccess⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract.** `is_real = 0` makes every gated conjunct
vacuous — including the `op_c` reader gate, which on a zero row is `0 - 0`. What survives is the
two operand `isU64`s and the two zero flags. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (addwPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl,
    Readers.ALUTypeReader.WitnessAccess.padding rfl rfl⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .addw) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toAddwInputs
  padding := addwPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid
  padding_valid := proverAssumptions_padding

end SP1Clean.AddwChip
