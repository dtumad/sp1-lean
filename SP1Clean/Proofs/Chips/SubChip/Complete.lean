module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.SubChip.Formal

/-! # Sub instruction inputs

The event supplies the same CPU state and R-type register accesses as ADD.
The circuit computes the subtraction from those committed inputs.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `Sub` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def RTypeEvent.toSubInputs (e : RTypeEvent) : SubChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := rTypeReaderCols e

/-- The `Sub` chip's padding row: every column zero, `is_real = 0`. -/
@[expose] def subPaddingInputs : SubChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroRTypeReaderCols

end SP1Clean.TraceGen

namespace SP1Clean.SubChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed trace event builds a row the honest prover can complete.** Every conjunct of
`SubChip.ProverAssumptions` at the built input row follows from `RTypeEvent.WellFormed`, with no
residual side condition — identical to `AddChip.proverAssumptions_of_event`, because the two chips
share the reader blocks that carry the whole contract.

The `data` and `hint` are arbitrary: `Sub`'s prover contract reads neither (its witness payload is
`SubOperation.populateIR` over the input cells alone).
-/
theorem proverAssumptions_of_event {e : RTypeEvent} (h : e.WellFormed)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toSubInputs (p := p)) data hint := by
  exact ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, fun _ => Word.isU64_ofNat _, Or.inr rfl,
    h.witnessAccess⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract.** `is_real = 0` makes every gated conjunct
vacuous; what survives is the two operand `isU64`s, which the zero word satisfies. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (subPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl,
    Readers.RTypeReader.WitnessAccess.padding rfl⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .sub) (ProverAssumptions (p := p)) where
  active := RTypeEvent.toSubInputs
  padding := subPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid
  padding_valid := proverAssumptions_padding

end SP1Clean.SubChip
