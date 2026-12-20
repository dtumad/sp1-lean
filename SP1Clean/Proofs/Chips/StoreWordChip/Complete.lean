module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.StoreWordChip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # StoreWord instruction inputs

The immutable adapter reads `rs2` from `op_a_memory.prev_value`, including
the zero-register case. The offset selects which half of the memory cell to replace
with the low 32 bits of `rs2`. The row commits the merged value.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime]

/-! ## The StoreWord row's committed sub-word columns

Two columns SP1's `StoreWordChip::event_to_row` computes from the address, the RAM cell and the
`rs2` value. They are *inputs* to the Clean circuit (not witnesses), so the builder produces them. -/

omit [Fact p.Prime] in
/-- Bit 2 of the effective address — SP1's `offset_bit` for a 4-byte store, selecting the low (`0`)
or high (`1`) 32-bit half of the 8-byte RAM cell. The same column `LoadWord` commits. -/
@[expose] def storeWordOffsetBit (addr : ℕ) : ℕ := addr % 8 / 4

/-- The word a `SW` row writes: the RAM cell `mem` with the address-selected 32-bit half replaced
by the low 32 bits of the stored register value `reg`. The word half of the read-modify-write —
the memory bus is word-granular, so the untouched half is kept verbatim. -/
@[expose] def storeWordValue (mem reg addr : ℕ) : Word (ZMod p) :=
  if addr % 8 < 4 then
    #v[((reg % 2 ^ 16 : ℕ) : ZMod p), ((reg / 2 ^ 16 % 2 ^ 16 : ℕ) : ZMod p),
       ((mem / 2 ^ 32 % 2 ^ 16 : ℕ) : ZMod p), ((mem / 2 ^ 48 % 2 ^ 16 : ℕ) : ZMod p)]
  else
    #v[((mem % 2 ^ 16 : ℕ) : ZMod p), ((mem / 2 ^ 16 % 2 ^ 16 : ℕ) : ZMod p),
       ((reg % 2 ^ 16 : ℕ) : ZMod p), ((reg / 2 ^ 16 % 2 ^ 16 : ℕ) : ZMod p)]

/-- The merged word is a valid u64: every limb is a u16 residue, in both branches. -/
lemma storeWordValue_isU64 [Fact (2 ^ 24 < p)] (mem reg addr : ℕ) :
    Word.isU64 (storeWordValue (p := p) mem reg addr) := by
  have hp : 2 ^ 24 < p := Fact.out
  refine Word.isU64_of_cases ?_ ?_ ?_ ?_ <;>
    · rw [storeWordValue]
      split <;>
        · simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
            List.getElem_cons_succ]
          rw [ZMod.val_natCast_of_lt (by omega)]
          omega

/-- The `StoreWord` chip's committed input row for one event — a **real** row (`is_real = 1`). The
stored register value is the event's `prevA`: `op_a` is `rs2`, read through the immutable adapter. -/
@[expose] def MemoryEvent.toStoreWordInputs (e : MemoryEvent) : StoreWordChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)
  offset_bit := ((storeWordOffsetBit e.addr : ℕ) : ZMod p)
  store_value := storeWordValue e.prevMem e.prevA e.addr

private lemma MemoryEvent.toStoreWordInputs_offset_bit (e : MemoryEvent) :
    (e.toStoreWordInputs (p := p)).offset_bit
      = ((storeWordOffsetBit e.addr : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toStoreWordInputs_store_value (e : MemoryEvent) :
    (e.toStoreWordInputs (p := p)).store_value
      = storeWordValue e.prevMem e.prevA e.addr := rfl

private lemma MemoryEvent.toStoreWordInputs_prev_value (e : MemoryEvent) :
    (e.toStoreWordInputs (p := p)).memory_access.prev_value = Word.ofNat e.prevMem := rfl

private lemma MemoryEvent.toStoreWordInputs_op_a_value (e : MemoryEvent) :
    (e.toStoreWordInputs (p := p)).adapter.op_a_memory.prev_value = Word.ofNat e.prevA := rfl

end SP1Clean.TraceGen

namespace SP1Clean.StoreWordChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed, 4-byte-aligned store trace event builds a row the honest prover can complete.**

`halign` is the per-instruction fact `MemoryEvent.WellFormedStore` cannot carry, for the same reason
`JTypeEvent.UTypeImm` is separate: the record is shared by the whole memory family, and `SB` rows
are not aligned at all.

The `data` and `hint` are arbitrary: `StoreWord`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormedStore) (halign : e.Aligned 4)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toStoreWordInputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  -- the address the `AddressOperation` gadget sees, in both spellings its contract uses
  have haddr64 : (Word.toNat (e.toStoreWordInputs (p := p)).op_b_val
      + Word.toNat (e.toStoreWordInputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr :=
    addr_eq h.b_lt h.imm_lt
  have haddr48 : (Word.toNat (e.toStoreWordInputs (p := p)).op_b_val
      + Word.toNat (e.toStoreWordInputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  have halign' : e.addr % 4 = 0 := halign
  -- the offset bit: `4 · offset_bit = addr mod 8`, and it is `0` or `1` because the row is aligned
  have hoff8 : 4 * storeWordOffsetBit e.addr = e.addr % 8 := by
    rw [storeWordOffsetBit]; omega
  have hoffval : (((storeWordOffsetBit e.addr : ℕ) : ZMod p)).val = storeWordOffsetBit e.addr := by
    rw [ZMod.val_natCast_of_lt (by rw [storeWordOffsetBit]; omega)]
  -- the two address branches, as one disjunction over the offset bit and the four merged limbs
  have hsel : (((storeWordOffsetBit e.addr : ℕ) : ZMod p) = 0
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[0] = (Word.ofNat (p := p) e.prevA)[0]
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[1] = (Word.ofNat (p := p) e.prevA)[1]
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[2] = (Word.ofNat (p := p) e.prevMem)[2]
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[3] = (Word.ofNat (p := p) e.prevMem)[3])
      ∨ (((storeWordOffsetBit e.addr : ℕ) : ZMod p) = 1
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[0] = (Word.ofNat (p := p) e.prevMem)[0]
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[1] = (Word.ofNat (p := p) e.prevMem)[1]
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[2] = (Word.ofNat (p := p) e.prevA)[0]
        ∧ (storeWordValue (p := p) e.prevMem e.prevA e.addr)[3]
            = (Word.ofNat (p := p) e.prevA)[1]) := by
    by_cases hlow : e.addr % 8 < 4
    · refine Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [storeWordOffsetBit, Nat.div_eq_of_lt hlow, Nat.cast_zero]
      · rw [storeWordValue, ite_eq_left hlow, Word.ofNat_limb0]; simp
      · rw [storeWordValue, ite_eq_left hlow, Word.ofNat_limb1]; simp
      · rw [storeWordValue, ite_eq_left hlow, Word.ofNat_limb2]; simp
      · rw [storeWordValue, ite_eq_left hlow, Word.ofNat_limb3]; simp
    · refine Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [storeWordOffsetBit, show e.addr % 8 / 4 = 1 from by omega, Nat.cast_one]
      · rw [storeWordValue, ite_eq_right hlow, Word.ofNat_limb0]; simp
      · rw [storeWordValue, ite_eq_right hlow, Word.ofNat_limb1]; simp
      · rw [storeWordValue, ite_eq_right hlow, Word.ofNat_limb0]; simp
      · rw [storeWordValue, ite_eq_right hlow, Word.ofNat_limb1]; simp
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, ?_, Or.inr rfl, ⟨?_, ?_, ?_, ?_⟩,
    cpuState_spec e.clk e.pc h.clk_mod _ _ _,
    memoryAccess_spec h.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReaderImmutable_spec h.clk_mod h.opA_lt h.prevA_x0 h.prevTsA_lt h.prevTsB_lt _ _ _ _,
    fun _ => ⟨iTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩,
    fun _ => storeWordValue_isU64 _ _ _⟩
  -- the address fits in 48 bits, is above the reserved page, and is 4-byte aligned
  · rw [haddr64]; exact h.addr_lt
  · intro _
    rw [haddr48]; exact h.addr_ge
  · rw [haddr48]; exact halign'
  -- `4 · offset_bit = addr mod 8`
  · rw [MemoryEvent.toStoreWordInputs_offset_bit, hoffval, haddr48]; exact hoff8
  -- the four read-modify-write gates: in each branch the selected half is `rs2`, the other is kept
  · simp only [MemoryEvent.toStoreWordInputs_store_value, MemoryEvent.toStoreWordInputs_prev_value,
      MemoryEvent.toStoreWordInputs_op_a_value, MemoryEvent.toStoreWordInputs_offset_bit]
    rcases hsel with ⟨ho, hs, -, -, -⟩ | ⟨ho, hs, -, -, -⟩ <;> rw [ho] <;> linear_combination hs
  · simp only [MemoryEvent.toStoreWordInputs_store_value, MemoryEvent.toStoreWordInputs_prev_value,
      MemoryEvent.toStoreWordInputs_op_a_value, MemoryEvent.toStoreWordInputs_offset_bit]
    rcases hsel with ⟨ho, -, hs, -, -⟩ | ⟨ho, -, hs, -, -⟩ <;> rw [ho] <;> linear_combination hs
  · simp only [MemoryEvent.toStoreWordInputs_store_value, MemoryEvent.toStoreWordInputs_prev_value,
      MemoryEvent.toStoreWordInputs_op_a_value, MemoryEvent.toStoreWordInputs_offset_bit]
    rcases hsel with ⟨ho, -, -, hs, -⟩ | ⟨ho, -, -, hs, -⟩ <;> rw [ho] <;> linear_combination hs
  · simp only [MemoryEvent.toStoreWordInputs_store_value, MemoryEvent.toStoreWordInputs_prev_value,
      MemoryEvent.toStoreWordInputs_op_a_value, MemoryEvent.toStoreWordInputs_offset_bit]
    rcases hsel with ⟨ho, -, -, -, hs⟩ | ⟨ho, -, -, -, hs⟩ <;> rw [ho] <;> linear_combination hs

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .storeWord) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toStoreWordInputs
  padding :=
    { is_real := 0
      state := zeroCPUStateCols
      adapter := zeroITypeReaderCols
      memory_access := zeroMemoryAccessCols
      offset_bit := 0
      store_value := #v[0, 0, 0, 0] }
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := by
    intro data hint
    unfold ProverAssumptions Inputs.op_b_val Inputs.op_c_imm
    memory_padding

end SP1Clean.StoreWordChip
