module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.LoadHalfChip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # LoadHalf instruction inputs

Address bits 1 and 2 select one of four 16-bit limbs in the memory cell.
`memLimb_cases` supplies the four selection equations for LH and LHU.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `LoadHalf` chip's committed input row for one event — a **real** row. The two selectors are
read off the event's opcode discriminant (`Opcode::LH = 30`, `Opcode::LHU = 33`). -/
@[expose] def MemoryEvent.toLoadHalfInputs (e : MemoryEvent) : LoadHalfChip.Inputs (ZMod p) where
  is_lh := if e.opcode = 30 then 1 else 0
  is_lhu := if e.opcode = 30 then 0 else 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)
  offset_bit := #v[((memLimbIndex e.addr % 2 : ℕ) : ZMod p),
                   ((memLimbIndex e.addr / 2 : ℕ) : ZMod p)]
  selected_half := ((memLimb e.prevMem e.addr : ℕ) : ZMod p)
  msb := if e.opcode = 30 ∧ 32768 ≤ memLimb e.prevMem e.addr then 1 else 0

private lemma MemoryEvent.toLoadHalfInputs_offset_bit_zero (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).offset_bit[0]
      = ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadHalfInputs_offset_bit_one (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).offset_bit[1]
      = ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadHalfInputs_selected_half (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).selected_half
      = ((memLimb e.prevMem e.addr : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadHalfInputs_prev_value (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).memory_access.prev_value = Word.ofNat e.prevMem := rfl

private lemma MemoryEvent.toLoadHalfInputs_is_lh (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).is_lh = if e.opcode = 30 then 1 else 0 := rfl

private lemma MemoryEvent.toLoadHalfInputs_is_lhu (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).is_lhu = if e.opcode = 30 then 0 else 1 := rfl

private lemma MemoryEvent.toLoadHalfInputs_msb (e : MemoryEvent) :
    (e.toLoadHalfInputs (p := p)).msb
      = if e.opcode = 30 ∧ 32768 ≤ memLimb e.prevMem e.addr then 1 else 0 := rfl

end SP1Clean.TraceGen

namespace SP1Clean.LoadHalfChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- **A well-formed, 2-byte-aligned memory trace event builds a row the honest prover can
complete.** `halign` is the per-instruction alignment fact (see `MemoryEvent.Aligned`). -/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormed) (halign : e.Aligned 2)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toLoadHalfInputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  have hi := h.toITypeWellFormed
  have haddr64 : (Word.toNat (e.toLoadHalfInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadHalfInputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr := addr_eq hi.b_lt hi.imm_lt
  have haddr48 : (Word.toNat (e.toLoadHalfInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadHalfInputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  have halign' : e.addr % 2 = 0 := halign
  have hidx : memLimbIndex e.addr < 4 := by rw [memLimbIndex]; omega
  have hval0 : (((memLimbIndex e.addr % 2 : ℕ) : ZMod p)).val = memLimbIndex e.addr % 2 :=
    ZMod.val_natCast_of_lt (by omega)
  have hval1 : (((memLimbIndex e.addr / 2 : ℕ) : ZMod p)).val = memLimbIndex e.addr / 2 :=
    ZMod.val_natCast_of_lt (by omega)
  have hlimbs := Word.lt_cases_of_isU64 (Word.isU64_ofNat (p := p) e.prevMem)
  have hselHigh_lt : memLimb e.prevMem e.addr < 2 ^ 16 := by
    rw [memLimb]; omega
  -- the four address branches: the two committed offset bits, and which limb they select
  have hsel := memLimb_cases (p := p) e.prevMem e.addr
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, ?_, ?_, ?_,
    hlimbs.1, hlimbs.2.1, hlimbs.2.2.1, hlimbs.2.2.2, ?_, ?_, ?_,
    iTypeReaderCols_op_a_0_eq_zero hi.opA_ne_zero, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩,
    cpuState_spec e.clk e.pc hi.clk_mod _ _ _,
    memoryAccess_spec hi.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReader_spec hi _ _ _ _ _ _ _ _⟩
  -- the address fits in 48 bits, is above the reserved page, and is 2-byte aligned
  · rw [haddr64]; exact h.addr_lt
  · intro _
    rw [haddr48]; exact h.addr_ge
  · rw [haddr48]; exact halign'
  -- the two offset bits are binary, and decompose the address's low three bits
  · show ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) = 0 ∨ ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) = 1
    rcases (by omega : memLimbIndex e.addr % 2 = 0 ∨ memLimbIndex e.addr % 2 = 1) with hb | hb
    · exact Or.inl (by rw [hb, Nat.cast_zero])
    · exact Or.inr (by rw [hb, Nat.cast_one])
  · show ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) = 0 ∨ ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) = 1
    rcases (by omega : memLimbIndex e.addr / 2 = 0 ∨ memLimbIndex e.addr / 2 = 1) with hb | hb
    · exact Or.inl (by rw [hb, Nat.cast_zero])
    · exact Or.inr (by rw [hb, Nat.cast_one])
  · show 2 * (((memLimbIndex e.addr % 2 : ℕ) : ZMod p)).val
      + 4 * (((memLimbIndex e.addr / 2 : ℕ) : ZMod p)).val = _
    rw [hval0, hval1, haddr48, memLimbIndex]
    omega
  -- the two opcode selectors, and their sum
  · rw [MemoryEvent.toLoadHalfInputs_is_lh]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [MemoryEvent.toLoadHalfInputs_is_lhu]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · right
    show (e.toLoadHalfInputs (p := p)).is_lh + (e.toLoadHalfInputs (p := p)).is_lhu = 1
    rw [MemoryEvent.toLoadHalfInputs_is_lh, MemoryEvent.toLoadHalfInputs_is_lhu]
    split
    · rw [add_zero]
    · rw [zero_add]
  -- the four offset-selection gates: an equality in the selected branch, a zero factor otherwise
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadHalfInputs_offset_bit_zero,
        MemoryEvent.toLoadHalfInputs_offset_bit_one, MemoryEvent.toLoadHalfInputs_selected_half,
        MemoryEvent.toLoadHalfInputs_prev_value, Nat.cast_one, h0, h1, hs, sub_self, mul_zero,
        zero_mul]
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadHalfInputs_offset_bit_zero,
        MemoryEvent.toLoadHalfInputs_offset_bit_one, MemoryEvent.toLoadHalfInputs_selected_half,
        MemoryEvent.toLoadHalfInputs_prev_value, h0, h1, hs, sub_self, mul_zero,
        zero_mul]
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadHalfInputs_offset_bit_zero,
        MemoryEvent.toLoadHalfInputs_offset_bit_one, MemoryEvent.toLoadHalfInputs_selected_half,
        MemoryEvent.toLoadHalfInputs_prev_value, Nat.cast_one, h0, h1, hs, sub_self, mul_zero,
        zero_mul]
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadHalfInputs_offset_bit_zero,
        MemoryEvent.toLoadHalfInputs_offset_bit_one, MemoryEvent.toLoadHalfInputs_selected_half,
        MemoryEvent.toLoadHalfInputs_prev_value, h0, h1, hs, sub_self, mul_zero,
        zero_mul]
  -- LHU zero-extends: the sign bit is built as `0` unless the row is an `LH`
  · show (e.toLoadHalfInputs (p := p)).is_lhu * (e.toLoadHalfInputs (p := p)).msb = 0
    rw [MemoryEvent.toLoadHalfInputs_msb, MemoryEvent.toLoadHalfInputs_is_lhu]
    by_cases hop : e.opcode = 30
    · rw [ite_eq_left hop, zero_mul]
    · rw [ite_eq_right hop, ite_eq_right (by tauto), mul_zero]
  -- the MSB gadget
  · show (e.toLoadHalfInputs (p := p)).msb = 0 ∨ (e.toLoadHalfInputs (p := p)).msb = 1
    rw [MemoryEvent.toLoadHalfInputs_msb]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hlh
    have hop : e.opcode = 30 := by
      by_contra hne
      rw [MemoryEvent.toLoadHalfInputs_is_lh, ite_eq_right hne] at hlh
      exact zero_ne_one hlh
    show (if e.opcode = 30 ∧ 32768 ≤ memLimb e.prevMem e.addr then (1 : ZMod p) else 0)
      = if 32768 ≤ (((memLimb e.prevMem e.addr : ℕ) : ZMod p)).val then 1 else 0
    rw [ZMod.val_natCast_of_lt (by omega)]
    by_cases hb : 32768 ≤ memLimb e.prevMem e.addr
    · rw [ite_eq_left ⟨hop, hb⟩, ite_eq_left hb]
    · rw [ite_eq_right (by tauto), ite_eq_right hb]

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .loadHalf) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toLoadHalfInputs
  padding :=
    { is_lh := 0
      is_lhu := 0
      state := zeroCPUStateCols
      adapter := zeroITypeReaderCols
      memory_access := zeroMemoryAccessCols
      offset_bit := #v[0, 0]
      selected_half := 0
      msb := 0 }
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := by
    intro data hint
    unfold ProverAssumptions Inputs.op_b_val Inputs.op_c_imm isReal U16MSBOperation.Spec
    memory_padding

end SP1Clean.LoadHalfChip
