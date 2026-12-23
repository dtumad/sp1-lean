module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.RegisterInputs
public import SP1Clean.Proofs.Chips.BitwiseChip.Formal

/-! # Bitwise instruction inputs

Each event supplies three opcode selectors whose sum is the row's activity.
The ALU adapter handles register and immediate operands. Padding uses zero operands
and selectors.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The three variant selectors of a `Bitwise` row, in the chip's own column order (`is_xor`,
`is_or`, `is_and`), read off the executor's opcode discriminant (`Opcode::{XOR, OR, AND} = 3, 4,
5`). The same numbers appear in the chip's `cpu_opcode` expression `is_xor·3 + is_or·4 + is_and·5`,
which is what the Program-bus fetch checks them against. -/
@[expose] def bitwiseFlags (opcode : ℕ) : Vector (ZMod p) 3 :=
  #v[if opcode = 3 then 1 else 0, if opcode = 4 then 1 else 0, if opcode = 5 then 1 else 0]

/-- Reader columns and selectors determined by one event's opcode. -/
@[expose] def ALUTypeEvent.toBitwiseInputs (e : ALUTypeEvent) : BitwiseChip.Inputs (ZMod p) where
  state := cpuStateCols e.clk e.pc
  adapter := aluTypeReaderCols e
  isXor := (bitwiseFlags e.opcode)[0]
  isOr := (bitwiseFlags e.opcode)[1]
  isAnd := (bitwiseFlags e.opcode)[2]

/-- SP1's all-zero inactive Bitwise input. -/
@[expose] def bitwisePaddingInputs : BitwiseChip.Inputs (ZMod p) where
  state := zeroCPUStateCols
  adapter := zeroALUTypeReaderCols
  isXor := 0
  isOr := 0
  isAnd := 0

variable [Fact p.Prime] [Fact (2 ^ 24 < p)]

omit [Fact (2 ^ 24 < p)] in
/-- A routed Bitwise event supplies boolean selectors with sum one. -/
lemma bitwiseFlags_spec {e : ALUTypeEvent} (hop : e.IsBitwise) :
    ((bitwiseFlags (p := p) e.opcode)[0] = 0 ∨ (bitwiseFlags (p := p) e.opcode)[0] = 1) ∧
    ((bitwiseFlags (p := p) e.opcode)[1] = 0 ∨ (bitwiseFlags (p := p) e.opcode)[1] = 1) ∧
    ((bitwiseFlags (p := p) e.opcode)[2] = 0 ∨ (bitwiseFlags (p := p) e.opcode)[2] = 1) ∧
    (bitwiseFlags (p := p) e.opcode)[0] + (bitwiseFlags (p := p) e.opcode)[1]
      + (bitwiseFlags (p := p) e.opcode)[2] = 1 := by
  obtain h | h | h := hop <;> simp [bitwiseFlags, h]

end SP1Clean.TraceGen

namespace SP1Clean.BitwiseChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- A routed, well-formed event satisfies the prover contract for arbitrary data and hints. -/
theorem proverAssumptions_of_event {e : ALUTypeEvent} (h : e.WellFormed) (hop : e.IsBitwise)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toBitwiseInputs (p := p)) data hint := by
  obtain ⟨hf0, hf1, hf2, hsum⟩ := bitwiseFlags_spec (p := p) hop
  have hreal : (e.toBitwiseInputs (p := p)).is_real = 1 := hsum
  simp only [ProverAssumptions, hreal]
  exact ⟨Word.isU64_ofNat _, aluTypeOpCCols_prev_value_isU64 e, fun _ => Word.isU64_ofNat _,
    Or.inr trivial, hf0, hf1, hf2, h.witnessAccess⟩

omit [Fact (2 ^ 24 < p)] in
/-- Zero selectors and operands satisfy the complete padding contract for any hint. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (bitwisePaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hreal : (bitwisePaddingInputs (p := p)).is_real = 0 := by simp [bitwisePaddingInputs]
  simp only [ProverAssumptions, hreal]
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    Readers.ALUTypeReader.WitnessAccess.padding rfl rfl⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .bitwise) (ProverAssumptions (p := p)) where
  active := ALUTypeEvent.toBitwiseInputs
  padding := bitwisePaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.BitwiseChip
