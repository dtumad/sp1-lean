module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.LoadWordChip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # LoadWord instruction inputs

The memory event and four-byte alignment determine which 32-bit half of the
64-bit cell to load. The row commits the offset, selected word and sign bit for LW.
LWU sets the sign bit to zero. The inactive row uses a zero address because the
reserved-page check applies only to active rows.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-! ## The LoadWord row's committed sub-word columns

Three columns SP1's `LoadWordChip::event_to_row` computes from the address and the RAM cell. They
are *inputs* to the Clean circuit (not witnesses), so the builder has to produce them. -/

/-- Bit 2 of the effective address — SP1's `offset_bit` for a 4-byte load, selecting the low
(`0`) or high (`1`) 32-bit half of the 8-byte RAM cell. -/
@[expose] def loadWordOffsetBit (addr : ℕ) : ℕ := addr % 8 / 4

/-- The `ℕ` value of the selected half's **high** u16 limb — the limb whose top bit an `LW` row
sign-extends. -/
@[expose] def loadWordSelectedHigh (mem addr : ℕ) : ℕ :=
  if addr % 8 < 4 then mem / 2 ^ 16 % 2 ^ 16 else mem / 2 ^ 48 % 2 ^ 16

/-- The selected 32-bit half of the RAM cell, as the two committed u16 limbs `selected_word`. -/
@[expose] def loadWordSelected (mem addr : ℕ) : fields 2 (ZMod p) :=
  if addr % 8 < 4 then
    #v[((mem % 2 ^ 16 : ℕ) : ZMod p), ((mem / 2 ^ 16 % 2 ^ 16 : ℕ) : ZMod p)]
  else
    #v[((mem / 2 ^ 32 % 2 ^ 16 : ℕ) : ZMod p), ((mem / 2 ^ 48 % 2 ^ 16 : ℕ) : ZMod p)]

/-- The `LoadWord` chip's committed input row for one event — a **real** row. The two selectors are
read off the event's opcode discriminant (`Opcode::LW = 31`, `Opcode::LWU = 34`), exactly as
`UType`'s `is_auipc` is. -/
@[expose] def MemoryEvent.toLoadWordInputs (e : MemoryEvent) : LoadWordChip.Inputs (ZMod p) where
  is_lw := if e.opcode = 31 then 1 else 0
  is_lwu := if e.opcode = 31 then 0 else 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)
  offset_bit := ((loadWordOffsetBit e.addr : ℕ) : ZMod p)
  selected_word := loadWordSelected e.prevMem e.addr
  msb := if e.opcode = 31 ∧ 32768 ≤ loadWordSelectedHigh e.prevMem e.addr then 1 else 0

lemma MemoryEvent.toLoadWordInputs_state (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).state = cpuStateCols e.clk e.pc := rfl

lemma MemoryEvent.toLoadWordInputs_adapter (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).adapter = iTypeReaderCols e.toITypeEvent := rfl

lemma MemoryEvent.toLoadWordInputs_memory_access (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).memory_access
      = memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1) := rfl

private lemma MemoryEvent.toLoadWordInputs_offset_bit (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).offset_bit = ((loadWordOffsetBit e.addr : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadWordInputs_is_lw (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).is_lw = if e.opcode = 31 then 1 else 0 := rfl

private lemma MemoryEvent.toLoadWordInputs_is_lwu (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).is_lwu = if e.opcode = 31 then 0 else 1 := rfl

private lemma MemoryEvent.toLoadWordInputs_msb (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).msb
      = if e.opcode = 31 ∧ 32768 ≤ loadWordSelectedHigh e.prevMem e.addr then 1 else 0 := rfl

lemma MemoryEvent.toLoadWordInputs_selected_word (e : MemoryEvent) :
    (e.toLoadWordInputs (p := p)).selected_word = loadWordSelected e.prevMem e.addr := rfl

end SP1Clean.TraceGen

namespace SP1Clean.LoadWordChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed, 4-byte-aligned memory trace event builds a row the honest prover can complete.**

`halign` is the per-instruction fact `MemoryEvent.WellFormed` cannot carry, for the same reason
`JTypeEvent.UTypeImm` is separate: the record is shared by the whole memory family, and `LB`/`LBU`
rows are not aligned at all.

The `data` and `hint` are arbitrary: `LoadWord`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormed) (halign : e.Aligned 4)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toLoadWordInputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  have hi := h.toITypeWellFormed
  -- the address the `AddressOperation` gadget sees, in both spellings its contract uses
  have haddr64 : (Word.toNat (e.toLoadWordInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadWordInputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr := addr_eq hi.b_lt hi.imm_lt
  have haddr48 : (Word.toNat (e.toLoadWordInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadWordInputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  have halign' : e.addr % 4 = 0 := halign
  -- the offset bit: `4 · offset_bit = addr mod 8`, and it is `0` or `1` because the row is aligned
  have hoff8 : 4 * loadWordOffsetBit e.addr = e.addr % 8 := by
    rw [loadWordOffsetBit]; omega
  have hoffval : (((loadWordOffsetBit e.addr : ℕ) : ZMod p)).val = loadWordOffsetBit e.addr := by
    rw [ZMod.val_natCast_of_lt (by rw [loadWordOffsetBit]; omega)]
  -- the selected half's high limb, and the branch-free facts about it
  have hselHigh_lt : loadWordSelectedHigh e.prevMem e.addr < 2 ^ 16 := by
    rw [loadWordSelectedHigh]; split <;> omega
  have hsw1 : (loadWordSelected (p := p) e.prevMem e.addr)[1]
      = ((loadWordSelectedHigh e.prevMem e.addr : ℕ) : ZMod p) := by
    rw [loadWordSelected, loadWordSelectedHigh]; split <;> rfl
  -- the two address branches, as one disjunction over the offset bit and the selected limbs
  have hsel : (((loadWordOffsetBit e.addr : ℕ) : ZMod p) = 0
        ∧ (loadWordSelected (p := p) e.prevMem e.addr)[0] = (Word.ofNat (p := p) e.prevMem)[0]
        ∧ (loadWordSelected (p := p) e.prevMem e.addr)[1] = (Word.ofNat (p := p) e.prevMem)[1])
      ∨ (((loadWordOffsetBit e.addr : ℕ) : ZMod p) = 1
        ∧ (loadWordSelected (p := p) e.prevMem e.addr)[0] = (Word.ofNat (p := p) e.prevMem)[2]
        ∧ (loadWordSelected (p := p) e.prevMem e.addr)[1]
            = (Word.ofNat (p := p) e.prevMem)[3]) := by
    by_cases hlow : e.addr % 8 < 4
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rw [loadWordOffsetBit, Nat.div_eq_of_lt hlow, Nat.cast_zero]
      · rw [loadWordSelected, ite_eq_left hlow, Word.ofNat_limb0]; rfl
      · rw [loadWordSelected, ite_eq_left hlow, Word.ofNat_limb1]; rfl
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [loadWordOffsetBit, show e.addr % 8 / 4 = 1 from by omega, Nat.cast_one]
      · rw [loadWordSelected, ite_eq_right hlow, Word.ofNat_limb2]; rfl
      · rw [loadWordSelected, ite_eq_right hlow, Word.ofNat_limb3]; rfl
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, ?_, Word.isU64_ofNat _, ?_, ?_, ?_,
    iTypeReaderCols_op_a_0_eq_zero hi.opA_ne_zero, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩,
    cpuState_spec e.clk e.pc hi.clk_mod _ _ _,
    memoryAccess_spec hi.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReader_spec hi _ _ _ _ _ _ _ _⟩
  -- the address fits in 48 bits, is above the reserved page, and is 4-byte aligned
  · rw [haddr64]; exact h.addr_lt
  · intro _
    rw [haddr48]; exact h.addr_ge
  · rw [haddr48]; exact halign'
  -- `4 · offset_bit = addr mod 8`
  · rw [MemoryEvent.toLoadWordInputs_offset_bit, hoffval, haddr48]; exact hoff8
  -- the two opcode selectors, and their sum
  · rw [MemoryEvent.toLoadWordInputs_is_lw]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [MemoryEvent.toLoadWordInputs_is_lwu]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · right
    show (e.toLoadWordInputs (p := p)).is_lw + (e.toLoadWordInputs (p := p)).is_lwu = 1
    rw [MemoryEvent.toLoadWordInputs_is_lw, MemoryEvent.toLoadWordInputs_is_lwu]
    split
    · rw [add_zero]
    · rw [zero_add]
  -- the four offset-selection gates: an equality in the selected branch, a zero factor in the other
  · rcases hsel with ⟨ho, hs0, -⟩ | ⟨ho, -, -⟩
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[0] - (Word.ofNat (p := p) e.prevMem)[0])
        * (((loadWordOffsetBit e.addr : ℕ) : ZMod p) - 1) = 0
      rw [hs0, sub_self, zero_mul]
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[0] - (Word.ofNat (p := p) e.prevMem)[0])
        * (((loadWordOffsetBit e.addr : ℕ) : ZMod p) - 1) = 0
      rw [ho, sub_self, mul_zero]
  · rcases hsel with ⟨ho, -, hs1⟩ | ⟨ho, -, -⟩
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[1] - (Word.ofNat (p := p) e.prevMem)[1])
        * (((loadWordOffsetBit e.addr : ℕ) : ZMod p) - 1) = 0
      rw [hs1, sub_self, zero_mul]
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[1] - (Word.ofNat (p := p) e.prevMem)[1])
        * (((loadWordOffsetBit e.addr : ℕ) : ZMod p) - 1) = 0
      rw [ho, sub_self, mul_zero]
  · rcases hsel with ⟨ho, -, -⟩ | ⟨-, hs0, -⟩
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[0] - (Word.ofNat (p := p) e.prevMem)[2])
        * ((loadWordOffsetBit e.addr : ℕ) : ZMod p) = 0
      rw [ho, mul_zero]
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[0] - (Word.ofNat (p := p) e.prevMem)[2])
        * ((loadWordOffsetBit e.addr : ℕ) : ZMod p) = 0
      rw [hs0, sub_self, zero_mul]
  · rcases hsel with ⟨ho, -, -⟩ | ⟨-, -, hs1⟩
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[1] - (Word.ofNat (p := p) e.prevMem)[3])
        * ((loadWordOffsetBit e.addr : ℕ) : ZMod p) = 0
      rw [ho, mul_zero]
    · show ((loadWordSelected (p := p) e.prevMem e.addr)[1] - (Word.ofNat (p := p) e.prevMem)[3])
        * ((loadWordOffsetBit e.addr : ℕ) : ZMod p) = 0
      rw [hs1, sub_self, zero_mul]
  -- LWU zero-extends: the sign bit is built as `0` unless the row is an `LW`
  · show (e.toLoadWordInputs (p := p)).msb * ((e.toLoadWordInputs (p := p)).is_lw - 1) = 0
    rw [MemoryEvent.toLoadWordInputs_msb, MemoryEvent.toLoadWordInputs_is_lw]
    by_cases hop : e.opcode = 31
    · rw [ite_eq_left hop, sub_self, mul_zero]
    · rw [ite_eq_right hop, ite_eq_right (by tauto), zero_mul]
  -- the MSB gadget: the bit is built from the selected high limb, and is binary either way
  · show (e.toLoadWordInputs (p := p)).msb = 0 ∨ (e.toLoadWordInputs (p := p)).msb = 1
    rw [MemoryEvent.toLoadWordInputs_msb]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hlw
    have hop : e.opcode = 31 := by
      by_contra hne
      rw [MemoryEvent.toLoadWordInputs_is_lw, ite_eq_right hne] at hlw
      exact zero_ne_one hlw
    show (if e.opcode = 31 ∧ 32768 ≤ loadWordSelectedHigh e.prevMem e.addr then (1 : ZMod p)
        else 0)
      = if 32768 ≤ ((loadWordSelected (p := p) e.prevMem e.addr)[1]).val then 1 else 0
    rw [hsw1, ZMod.val_natCast_of_lt (by omega)]
    by_cases hb : 32768 ≤ loadWordSelectedHigh e.prevMem e.addr
    · rw [ite_eq_left ⟨hop, hb⟩, ite_eq_left hb]
    · rw [ite_eq_right (by tauto), ite_eq_right hb]

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .loadWord) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toLoadWordInputs
  padding :=
    { is_lw := 0
      is_lwu := 0
      state := zeroCPUStateCols
      adapter := zeroITypeReaderCols
      memory_access := zeroMemoryAccessCols
      offset_bit := 0
      selected_word := #v[0, 0]
      msb := 0 }
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := by
    intro data hint
    unfold ProverAssumptions Inputs.op_b_val Inputs.op_c_imm isReal U16MSBOperation.Spec
    memory_padding

end SP1Clean.LoadWordChip
