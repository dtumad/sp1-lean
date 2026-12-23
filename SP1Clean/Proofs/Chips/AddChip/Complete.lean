module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.AddChip.Formal

/-! # Add instruction inputs

The compiler packs a valid R-type event into the CPU state and three register accesses.
The reader lemmas supply their clock and decode bounds. The zero padding input still
satisfies the two ungated operand range checks.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `Add` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def RTypeEvent.toAddInputs (e : RTypeEvent) : AddChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := rTypeReaderCols e

lemma RTypeEvent.toAddInputs_is_real (e : RTypeEvent) :
    (e.toAddInputs (p := p)).is_real = 1 := rfl

lemma RTypeEvent.toAddInputs_state (e : RTypeEvent) :
    (e.toAddInputs (p := p)).state = cpuStateCols e.clk e.pc := rfl

lemma RTypeEvent.toAddInputs_adapter (e : RTypeEvent) :
    (e.toAddInputs (p := p)).adapter = rTypeReaderCols e := rfl

/-- The `Add` chip's padding row: every column zero, `is_real = 0`. -/
@[expose] def addPaddingInputs : AddChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroRTypeReaderCols

end SP1Clean.TraceGen

namespace SP1Clean.AddChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed trace event builds a row the honest prover can complete.** Every conjunct of
`AddChip.ProverAssumptions` at the built input row follows from `RTypeEvent.WellFormed`, with no
residual side condition — the reader `Spec`s from the shared lemmas, the operand `isU64`s from the
limb split (which is why the event owes no range facts), and the two `is_real`-gated bundles from
the decode bounds and the committed previous-access clocks.

The `data` and `hint` are arbitrary: `Add`'s prover contract reads neither (its witness payload is
`AddOperation.populateIR` over the input cells alone). That is what lets a whole table share one
committed `ProverData`.
-/
theorem proverAssumptions_of_event {e : RTypeEvent} (h : e.WellFormed)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toAddInputs (p := p)) data hint := by
  exact ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, fun _ => Word.isU64_ofNat _, Or.inr rfl,
    h.witnessAccess⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract.** SP1 pads a chip's trace to a power-of-two
height with zero rows, and `is_real = 0` makes every gated conjunct vacuous; what survives is the
two operand `isU64`s (ungated, since the prover needs them to witness the arithmetic on *any*
row), which the zero word satisfies. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (addPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl,
    Readers.RTypeReader.WitnessAccess.padding rfl⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .add) (ProverAssumptions (p := p)) where
  active := RTypeEvent.toAddInputs
  padding := addPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid
  padding_valid := proverAssumptions_padding

end SP1Clean.AddChip
