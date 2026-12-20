module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
import SP1Clean.FormalModel.TraceGen.Readers
public import SP1Clean.Proofs.Chips.DivRemChip.Formal
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Congr
import SP1Clean.Proofs.Chips.DivRemChip.Populate.Bounds

/-! # DivRem instruction inputs

The event supplies seven selectors and the circuit derives DIVU as their complement.
`selectorFlags_toDivRemInputs` connects all eight selectors to the opcode. An inactive
row uses DIVU with dividend zero and divisor one, satisfying the ungated arithmetic
checks even on padding.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The seven supplied selectors in DIV, REM, REMU, DIVW, REMW, DIVUW, REMUW order.
DIVU is derived by the circuit. -/
@[expose] def divRemSelectors (opcode : ℕ) : Vector (ZMod p) 7 :=
  #v[if opcode = 15 then 1 else 0, if opcode = 17 then 1 else 0, if opcode = 18 then 1 else 0,
     if opcode = 25 then 1 else 0, if opcode = 27 then 1 else 0, if opcode = 26 then 1 else 0,
     if opcode = 28 then 1 else 0]

/-- The eight variant selectors the chip reads back, in its own column order (`is_div`, `is_divu`,
`is_rem`, `is_remu`, `is_divw`, `is_remw`, `is_divuw`, `is_remuw`) — the seven supplied ones with
`Opcode::DIVU = 16` restored in slot 1. These are the numbers the chip threads into its reader as
`is_divu·16 + is_remu·18 + is_div·15 + is_rem·17 + is_divw·25 + is_remw·27 + is_divuw·26 +
is_remuw·28`, which is what the Program-bus fetch checks them against. -/
@[expose] def divRemFlags (opcode : ℕ) : Vector (ZMod p) 8 :=
  #v[if opcode = 15 then 1 else 0, if opcode = 16 then 1 else 0, if opcode = 17 then 1 else 0,
     if opcode = 18 then 1 else 0, if opcode = 25 then 1 else 0, if opcode = 27 then 1 else 0,
     if opcode = 26 then 1 else 0, if opcode = 28 then 1 else 0]

/-- A real DivRem input row, including selectors from the event's opcode. -/
@[expose] def RTypeEvent.toDivRemInputs (e : RTypeEvent) : DivRemChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := rTypeReaderCols e
  selectors := divRemSelectors e.opcode

variable [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- The derived selectors identify the routed event's own opcode, including DIVU. -/
lemma selectorFlags_toDivRemInputs {e : RTypeEvent} (hop : e.IsDivRem) :
    DivRemChip.selectorFlags (e.toDivRemInputs (p := p)).selectors = divRemFlags e.opcode := by
  obtain h | h | h | h | h | h | h | h := hop <;>
    simp [DivRemChip.selectorFlags, RTypeEvent.toDivRemInputs, divRemSelectors, divRemFlags, h]

omit [Fact (2 ^ 24 < p)] in
/-- **The padding row is SP1's template, exhibited.** Exactly the three facts
`DivRemChip.ProverAssumptions` demands of an `is_real = 0` row — a zero `op_b` read, the `op_c`
read value `1`, and `is_divu = 1` — and the reason this chip's padding builder is not the shared
all-zero one. -/
lemma divRemPadding_isTemplate :
    (DivRemChip.paddingInputs (p := p)).op_b_val = #v[0, 0, 0, 0] ∧
      (DivRemChip.paddingInputs (p := p)).op_c_val = #v[1, 0, 0, 0] ∧
      DivRemChip.selectorFlags (DivRemChip.paddingInputs (p := p)).selectors = #v[0, 1, 0, 0, 0, 0, 0, 0] :=
  ⟨rfl, rfl, DivRemChip.selectorFlags_zero⟩

omit [Fact (2 ^ 24 < p)] in
/-- **The built flags name the event's instruction.** Weighted by the chip's own reader opcode —
`DivRemContract.encodedOpcode`'s eight coefficients, the expression `DivRemChip.main` threads into
`RTypeReader` and the Program-bus fetch checks — the selectors this builder supplies recombine to
the event's opcode discriminant. This is the statement that the selectors are *this* row's, not an
arbitrary one-hot vector. -/
lemma divRemFlags_opcode_eq {e : RTypeEvent} (hop : e.IsDivRem) :
    (divRemFlags (p := p) e.opcode)[0] * 15 + (divRemFlags (p := p) e.opcode)[1] * 16
        + (divRemFlags (p := p) e.opcode)[2] * 17 + (divRemFlags (p := p) e.opcode)[3] * 18
        + (divRemFlags (p := p) e.opcode)[4] * 25 + (divRemFlags (p := p) e.opcode)[5] * 27
        + (divRemFlags (p := p) e.opcode)[6] * 26 + (divRemFlags (p := p) e.opcode)[7] * 28
      = ((e.opcode : ℕ) : ZMod p) := by
  obtain h | h | h | h | h | h | h | h := hop <;> rw [h] <;> norm_num [divRemFlags]

omit [Fact (2 ^ 24 < p)] in
/-- **The flags of a real `DivRem` row are binary.** That is all the chip's `ProverAssumptions`
asks of the selectors — the one-hot *sum* is an identity of the derived encoding
(`DivRemChip.selectorFlags_sum_eq_one`), not an assumption. -/
lemma divRemFlags_spec {e : RTypeEvent} (hop : e.IsDivRem) :
    ((divRemFlags (p := p) e.opcode)[0] = 0 ∨ (divRemFlags (p := p) e.opcode)[0] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[1] = 0 ∨ (divRemFlags (p := p) e.opcode)[1] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[2] = 0 ∨ (divRemFlags (p := p) e.opcode)[2] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[3] = 0 ∨ (divRemFlags (p := p) e.opcode)[3] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[4] = 0 ∨ (divRemFlags (p := p) e.opcode)[4] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[5] = 0 ∨ (divRemFlags (p := p) e.opcode)[5] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[6] = 0 ∨ (divRemFlags (p := p) e.opcode)[6] = 1) ∧
    ((divRemFlags (p := p) e.opcode)[7] = 0 ∨ (divRemFlags (p := p) e.opcode)[7] = 1) := by
  obtain h | h | h | h | h | h | h | h := hop <;> simp [divRemFlags, h]

/-- The `op_c` read value of a `DivRem` padding row — the word `1` — is a u64, the one operand
`isU64` a non-zero padding row still owes. -/
lemma oneWord_isU64 : Word.isU64 (#v[1, 0, 0, 0] : Word (ZMod p)) := by
  have hp : 2 ^ 24 < p := Fact.out
  have : Fact (1 < p) := ⟨by omega⟩
  refine Word.isU64_of_cases ?_ (by simp) (by simp) (by simp)
  rw [show (#v[1, 0, 0, 0] : Word (ZMod p))[0] = 1 from rfl, ZMod.val_one]
  norm_num

end SP1Clean.TraceGen

namespace SP1Clean.DivRemChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- A routed, well-formed event satisfies the prover contract for arbitrary data and hints. -/
theorem proverAssumptions_of_event {e : RTypeEvent} (h : e.WellFormed) (hop : e.IsDivRem)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toDivRemInputs (p := p)) data hint := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := divRemFlags_spec (p := p) hop
  have hne : ¬((1 : ZMod p) = 0) := one_ne_zero
  simp only [ProverAssumptions, selectorFlags_toDivRemInputs hop]
  refine ⟨?_, ?_, ?_, ?_, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the two source operands, and the value the `op_a` write displaces: committed limb-wise, so
  -- `isU64` regardless of the event
  · exact Word.isU64_ofNat _
  · exact Word.isU64_ofNat _
  · exact fun _ => Word.isU64_ofNat _
  -- the row is real
  · exact Or.inr rfl
  -- the padding pin is a statement about `is_real = 0` rows only
  · exact fun hr => absurd hr hne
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

/-- The padding input satisfies the same contract, including its ungated arithmetic template. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (DivRemChip.paddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hflags : selectorFlags (DivRemChip.paddingInputs (p := p)).selectors =
      #v[0, 1, 0, 0, 0, 0, 0, 0] := selectorFlags_zero
  simp only [ProverAssumptions, hflags]
  refine ⟨hzero, oneWord_isU64, fun hr => absurd hr hne, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, rfl, fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne,
    fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne⟩ <;>
    -- the eight variant selectors from the padding inputs (SP1's `is_divu = 1`
    -- template), and last the template pin — this chip's one padding conjunct with real content
    first
      | exact fun _ => ⟨rfl, rfl, trivial⟩
      | simp

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .divRem) (ProverAssumptions (p := p)) where
  active := RTypeEvent.toDivRemInputs
  padding := DivRemChip.paddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.DivRemChip
