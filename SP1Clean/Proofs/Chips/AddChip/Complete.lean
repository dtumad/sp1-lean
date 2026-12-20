module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Readers
public import SP1Clean.Proofs.Chips.AddChip.Formal

/-! # Add instruction inputs

The compiler packs a valid R-type event into the CPU state and three register accesses.
The reader lemmas supply their clock and decode bounds. The zero padding input still
satisfies the two ungated operand range checks.
-/

public section

open Clean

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the two source operands, and the value the `op_a` write displaces: committed limb-wise, so
  -- `isU64` regardless of the event (`RTypeEvent.WellFormed` owes no limb bound)
  · exact Word.isU64_ofNat _
  · exact Word.isU64_ofNat _
  · exact fun _ => Word.isU64_ofNat _
  -- the row is real
  · exact Or.inr rfl
  -- `rd ≠ x0`, so the `op_a_0` zeroing flag is off
  · exact rTypeReaderCols_op_a_0_eq_zero h.opA_ne_zero
  -- the shared reader contracts: the state block, then the three register accesses
  · exact cpuState_spec e.clk e.pc h.clk_mod _ _ _
  · exact registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt
  · exact registerAccessCols_spec_opB h.clk_mod h.prevTsB_lt
  · exact registerAccessCols_spec_opC h.clk_mod h.prevTsC_lt
  -- the decode bounds the Program-bus fetch carries
  · exact fun _ => ⟨rTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩
  -- G1: the three pulled prior records' 24-bit access clocks
  · exact fun _ => ⟨registerAccessCols_prevLow_val_lt _ _ _,
      registerAccessCols_prevLow_val_lt _ _ _, registerAccessCols_prevLow_val_lt _ _ _⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract.** SP1 pads a chip's trace to a power-of-two
height with zero rows, and `is_real = 0` makes every gated conjunct vacuous; what survives is the
two operand `isU64`s (ungated, since the prover needs them to witness the arithmetic on *any*
row), which the zero word satisfies. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (addPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl, rfl, fun hr => absurd hr hne,
    fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne,
    fun hr => absurd hr hne, fun hr => absurd hr hne⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .add) (ProverAssumptions (p := p)) where
  active := RTypeEvent.toAddInputs
  padding := addPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid
  padding_valid := proverAssumptions_padding

end SP1Clean.AddChip
