module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Readers
public import SP1Clean.Proofs.Chips.AddiChip.Formal

/-! # Addi instruction inputs

The I-type adapter reads the second operand from the decoded immediate. Its two
register accesses cover the destination and the first operand. The same limb bounds
apply to the immediate and to the register words.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `Addi` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def ITypeEvent.toAddiInputs (e : ITypeEvent) : AddiChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e

/-- The `Addi` chip's padding row: every column zero, `is_real = 0`. -/
@[expose] def addiPaddingInputs : AddiChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroITypeReaderCols

end SP1Clean.TraceGen

namespace SP1Clean.AddiChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed trace event builds a row the honest prover can complete.** Every conjunct of
`AddiChip.ProverAssumptions` at the built input row follows from `ITypeEvent.WellFormed`, with no
residual side condition.

Note what the *immediate* costs the event: nothing beyond `imm_lt`. SP1's decoder hands the
executor an already-sign-extended `u64`, the builder commits its four residue limbs, and the
chip's `isU64 op_c_val` is therefore a property of the builder — the same reason the register
operands owe no limb bounds.

The `data` and `hint` are arbitrary: `Addi`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : ITypeEvent} (h : e.WellFormed)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toAddiInputs (p := p)) data hint := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the register source, the immediate word, and the value the `op_a` write displaces: all
  -- committed limb-wise, so `isU64` regardless of the event
  · exact Word.isU64_ofNat _
  · exact Word.isU64_ofNat _
  · exact fun _ => Word.isU64_ofNat _
  -- the row is real
  · exact Or.inr rfl
  -- `rd ≠ x0`, so the `op_a_0` zeroing flag is off
  · exact iTypeReaderCols_op_a_0_eq_zero h.opA_ne_zero
  -- the shared reader contracts: the state block, then the two register accesses
  · exact cpuState_spec e.clk e.pc h.clk_mod _ _ _
  · exact registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt
  · exact registerAccessCols_spec_opB h.clk_mod h.prevTsB_lt
  -- the decode bounds the Program-bus fetch carries
  · exact fun _ => ⟨iTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩
  -- G1: the two pulled prior records' 24-bit access clocks
  · exact fun _ => ⟨registerAccessCols_prevLow_val_lt _ _ _,
      registerAccessCols_prevLow_val_lt _ _ _⟩

omit [Fact (2 ^ 24 < p)] in
/-- **A padding row satisfies the same contract.** `is_real = 0` makes every gated conjunct
vacuous; what survives is the operand and immediate `isU64`s, which the zero word satisfies. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (addiPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl, rfl, fun hr => absurd hr hne,
    fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne,
    fun hr => absurd hr hne⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .addi) (ProverAssumptions (p := p)) where
  active := ITypeEvent.toAddiInputs
  padding := addiPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid
  padding_valid := proverAssumptions_padding

end SP1Clean.AddiChip
