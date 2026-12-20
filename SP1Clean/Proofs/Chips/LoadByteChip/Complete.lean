module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.LoadByteChip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # LoadByte instruction inputs

Address bits select a 16-bit limb and one of its bytes. LB commits the selected
byte's sign bit. LBU sets `msb` to zero even when that byte has its high bit set.
`highBitLbuEvent` checks this case with `0xff`.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The byte an `LB`/`LBU` row selects out of its u16 limb: the low byte at an even address, the
high byte at an odd one (`offset_bit[0]` is address bit 0). -/
@[expose] def loadByteSelected (mem addr : ℕ) : ℕ :=
  if addr % 2 = 0 then memLimb mem addr % 256 else memLimb mem addr / 256

/-- The `LoadByte` chip's committed input row for one event — a **real** row. The two selectors are
read off the event's opcode discriminant (`Opcode::LB = 29`, `Opcode::LBU = 32`), and the sign bit
is `byte >> 7` on an `LB` row and `0` on an `LBU` row, matching `load_byte.rs`'s two populate
branches. -/
@[expose] def MemoryEvent.toLoadByteInputs (e : MemoryEvent) : LoadByteChip.Inputs (ZMod p) where
  is_lb := if e.opcode = 29 then 1 else 0
  is_lbu := if e.opcode = 29 then 0 else 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)
  offset_bit := #v[((e.addr % 2 : ℕ) : ZMod p), ((memLimbIndex e.addr % 2 : ℕ) : ZMod p),
                   ((memLimbIndex e.addr / 2 : ℕ) : ZMod p)]
  selected_limb := ((memLimb e.prevMem e.addr : ℕ) : ZMod p)
  selected_limb_low_byte := ((memLimb e.prevMem e.addr % 256 : ℕ) : ZMod p)
  selected_byte := ((loadByteSelected e.prevMem e.addr : ℕ) : ZMod p)
  msb := if e.opcode = 29 ∧ 128 ≤ loadByteSelected e.prevMem e.addr then 1 else 0

private lemma MemoryEvent.toLoadByteInputs_offset_bit_zero (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).offset_bit[0] = ((e.addr % 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadByteInputs_offset_bit_one (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).offset_bit[1]
      = ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadByteInputs_offset_bit_two (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).offset_bit[2]
      = ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadByteInputs_selected_limb (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).selected_limb
      = ((memLimb e.prevMem e.addr : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadByteInputs_low_byte (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).selected_limb_low_byte
      = ((memLimb e.prevMem e.addr % 256 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadByteInputs_selected_byte (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).selected_byte
      = ((loadByteSelected e.prevMem e.addr : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadByteInputs_prev_value (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).memory_access.prev_value = Word.ofNat e.prevMem := rfl

private lemma MemoryEvent.toLoadByteInputs_is_lb (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).is_lb = if e.opcode = 29 then 1 else 0 := rfl

private lemma MemoryEvent.toLoadByteInputs_is_lbu (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).is_lbu = if e.opcode = 29 then 0 else 1 := rfl

private lemma MemoryEvent.toLoadByteInputs_msb (e : MemoryEvent) :
    (e.toLoadByteInputs (p := p)).msb
      = if e.opcode = 29 ∧ 128 ≤ loadByteSelected e.prevMem e.addr then 1 else 0 := rfl

end SP1Clean.TraceGen

namespace SP1Clean.LoadByteChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- **A well-formed `LB` or `LBU` trace event builds a row the honest prover can complete.** A byte
load needs no alignment; `hopcode` is precisely the chip's two-way routing condition. -/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormed)
    (hopcode : e.opcode = 29 ∨ e.opcode = 32)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toLoadByteInputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  have hi := h.toITypeWellFormed
  have haddr64 : (Word.toNat (e.toLoadByteInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadByteInputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr := addr_eq hi.b_lt hi.imm_lt
  have haddr48 : (Word.toNat (e.toLoadByteInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadByteInputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  have hlimb_lt : memLimb e.prevMem e.addr < 2 ^ 16 := memLimb_lt _ _
  have hbyte_lt : loadByteSelected e.prevMem e.addr < 256 := by
    rw [loadByteSelected]; split <;> omega
  have hidx : memLimbIndex e.addr < 4 := memLimbIndex_lt _
  have hsel := memLimb_cases (p := p) e.prevMem e.addr
  -- the sub-limb high byte the AIR forms as `(selected_limb - low_byte) · 256⁻¹`
  have hcast : ((memLimb e.prevMem e.addr : ℕ) : ZMod p)
      = ((memLimb e.prevMem e.addr % 256 : ℕ) : ZMod p)
        + ((memLimb e.prevMem e.addr / 256 : ℕ) : ZMod p) * 256 := by
    conv_lhs => rw [show memLimb e.prevMem e.addr
      = memLimb e.prevMem e.addr % 256 + memLimb e.prevMem e.addr / 256 * 256 from by omega]
    push_cast
    ring
  have hhigh : highByte (e.toLoadByteInputs (p := p))
      = ((memLimb e.prevMem e.addr / 256 : ℕ) : ZMod p) := by
    simp only [highByte, MemoryEvent.toLoadByteInputs_selected_limb,
      MemoryEvent.toLoadByteInputs_low_byte]
    rw [hcast, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ val_256_ne_zero, mul_one]
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, ?_, ?_, ?_, Word.isU64_ofNat _,
    ?_, ?_, ?_, iTypeReaderCols_op_a_0_eq_zero hi.opA_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_,
    cpuState_spec e.clk e.pc hi.clk_mod _ _ _,
    memoryAccess_spec hi.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReader_spec hi _ _ _ _ _ _ _ _⟩
  -- the address fits in 48 bits and is above the reserved page (a byte load needs no alignment)
  · rw [haddr64]; exact h.addr_lt
  · intro _
    rw [haddr48]; exact h.addr_ge
  -- the three offset bits decompose the address's low three bits, and are binary
  · show (((e.addr % 2 : ℕ) : ZMod p)).val + 2 * (((memLimbIndex e.addr % 2 : ℕ) : ZMod p)).val
      + 4 * (((memLimbIndex e.addr / 2 : ℕ) : ZMod p)).val = _
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega), haddr48, memLimbIndex]
    omega
  · show ((e.addr % 2 : ℕ) : ZMod p) = 0 ∨ ((e.addr % 2 : ℕ) : ZMod p) = 1
    rcases (by omega : e.addr % 2 = 0 ∨ e.addr % 2 = 1) with hb | hb
    · exact Or.inl (by rw [hb, Nat.cast_zero])
    · exact Or.inr (by rw [hb, Nat.cast_one])
  · rcases hsel with ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · exact Or.inl h0
    · exact Or.inr h0
  · rcases hsel with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inr h1
  -- the two opcode selectors, and their sum
  · rw [MemoryEvent.toLoadByteInputs_is_lb]
    split <;> simp
  · rw [MemoryEvent.toLoadByteInputs_is_lbu]
    split <;> simp
  · right
    show (e.toLoadByteInputs (p := p)).is_lb + (e.toLoadByteInputs (p := p)).is_lbu = 1
    rw [MemoryEvent.toLoadByteInputs_is_lb, MemoryEvent.toLoadByteInputs_is_lbu]
    split <;> simp
  -- the three byte-valued columns
  · show (((memLimb e.prevMem e.addr % 256 : ℕ) : ZMod p)).val < 256
    rw [ZMod.val_natCast_of_lt (by omega)]; omega
  · rw [hhigh, ZMod.val_natCast_of_lt (by omega)]; omega
  · show (((loadByteSelected e.prevMem e.addr : ℕ) : ZMod p)).val < 256
    rw [ZMod.val_natCast_of_lt (by omega)]; omega
  -- the sign bit: always binary; on `LB` it is the selected byte's high bit
  · show (e.toLoadByteInputs (p := p)).msb = 0 ∨ (e.toLoadByteInputs (p := p)).msb = 1
    rw [MemoryEvent.toLoadByteInputs_msb]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro hlb_row
    have hlb : e.opcode = 29 := by
      rw [MemoryEvent.toLoadByteInputs_is_lb] at hlb_row
      split at hlb_row
      · assumption
      · exact absurd hlb_row zero_ne_one
    show (e.toLoadByteInputs (p := p)).msb = 1
      ↔ 128 ≤ (((loadByteSelected e.prevMem e.addr : ℕ) : ZMod p)).val
    rw [MemoryEvent.toLoadByteInputs_msb, ZMod.val_natCast_of_lt (by omega)]
    by_cases hb : 128 ≤ loadByteSelected e.prevMem e.addr
    · rw [ite_eq_left ⟨hlb, hb⟩]
      exact ⟨fun _ => hb, fun _ => rfl⟩
    · rw [ite_eq_right (by tauto)]
      exact ⟨fun hz => absurd hz zero_ne_one, fun hc => absurd hc hb⟩
  -- `LBU` always zero-extends, independently of the selected byte's high bit.
  · intro hlbu_row
    have hnotlb : e.opcode ≠ 29 := by
      intro hlb
      rw [MemoryEvent.toLoadByteInputs_is_lbu, ite_eq_left hlb] at hlbu_row
      exact zero_ne_one hlbu_row
    show (e.toLoadByteInputs (p := p)).msb = 0
    rw [MemoryEvent.toLoadByteInputs_msb, ite_eq_right (fun h => hnotlb h.1)]
  -- the four limb-selection gates
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadByteInputs_offset_bit_one,
        MemoryEvent.toLoadByteInputs_offset_bit_two, MemoryEvent.toLoadByteInputs_selected_limb,
        MemoryEvent.toLoadByteInputs_prev_value, Nat.cast_one, h0, h1, hs, sub_self, mul_zero,
        zero_mul]
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadByteInputs_offset_bit_one,
        MemoryEvent.toLoadByteInputs_offset_bit_two, MemoryEvent.toLoadByteInputs_selected_limb,
        MemoryEvent.toLoadByteInputs_prev_value, h0, h1, hs, sub_self, mul_zero, zero_mul]
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadByteInputs_offset_bit_one,
        MemoryEvent.toLoadByteInputs_offset_bit_two, MemoryEvent.toLoadByteInputs_selected_limb,
        MemoryEvent.toLoadByteInputs_prev_value, Nat.cast_one, h0, h1, hs, sub_self, mul_zero,
        zero_mul]
  · rcases hsel with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ <;>
      simp only [MemoryEvent.toLoadByteInputs_offset_bit_one,
        MemoryEvent.toLoadByteInputs_offset_bit_two, MemoryEvent.toLoadByteInputs_selected_limb,
        MemoryEvent.toLoadByteInputs_prev_value, h0, h1, hs, sub_self, mul_zero, zero_mul]
  -- the byte mux: address bit 0 picks the limb's high byte, its complement the low byte
  · show (e.toLoadByteInputs (p := p)).selected_byte
      = (e.toLoadByteInputs (p := p)).offset_bit[0] * highByte (e.toLoadByteInputs (p := p))
        + (1 - (e.toLoadByteInputs (p := p)).offset_bit[0])
          * (e.toLoadByteInputs (p := p)).selected_limb_low_byte
    rw [MemoryEvent.toLoadByteInputs_selected_byte, MemoryEvent.toLoadByteInputs_offset_bit_zero,
      MemoryEvent.toLoadByteInputs_low_byte, hhigh, loadByteSelected]
    by_cases hb : e.addr % 2 = 0
    · rw [ite_eq_left hb, hb, Nat.cast_zero, zero_mul, zero_add, sub_zero, Nat.cast_one, one_mul]
    · rw [ite_eq_right hb, show e.addr % 2 = 1 from by omega, Nat.cast_one, one_mul, sub_self, zero_mul,
        add_zero]

/-! ## High-bit unsigned-load regression -/

/-- A concrete well-formed `LBU` event loading the low byte `0xff` from address `0x10000`. This is
the smallest direct regression for the old contradictory prover contract: the selected byte has
its high bit set, while the unsigned result must still use `msb = 0`. -/
@[expose] def highBitLbuEvent : MemoryEvent where
  clk := 1
  pc := 0
  opcode := 32
  opA := 1
  opB := 2
  imm := 0
  b := 2 ^ 16
  prevA := 0
  prevTsA := 0
  prevTsB := 0
  prevMem := 255
  prevTsMem := 0

/-- The concrete high-bit unsigned-load event satisfies the execution-side memory-event contract. -/
theorem highBitLbuEvent_wellFormed : highBitLbuEvent.WellFormed := by
  refine ⟨?_, by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent, MemoryEvent.addr],
    by norm_num [highBitLbuEvent, MemoryEvent.addr], by norm_num [highBitLbuEvent],
    by norm_num [highBitLbuEvent]⟩
  exact ⟨by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent],
    by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent],
    by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent],
    by norm_num [highBitLbuEvent], by norm_num [highBitLbuEvent]⟩

omit [Fact (2 ^ 24 < p)] in
/-- The regression event really selects `0xff`, not a low-bit stand-in. -/
theorem highBitLbuEvent_selectedByte :
    (highBitLbuEvent.toLoadByteInputs (p := p)).selected_byte = (255 : ZMod p) := by
  norm_num [MemoryEvent.toLoadByteInputs, highBitLbuEvent, loadByteSelected, memLimb, memLimbIndex,
    MemoryEvent.addr]

omit [Fact (2 ^ 24 < p)] in
/-- The honest row builder zero-extends that `0xff`: the committed extension bit is zero. -/
theorem highBitLbuEvent_msb :
    (highBitLbuEvent.toLoadByteInputs (p := p)).msb = 0 := by
  norm_num [MemoryEvent.toLoadByteInputs, highBitLbuEvent]

/-- **Concrete non-vacuity:** an `LBU` row whose selected byte has its high bit set satisfies the
full chip prover contract and therefore has a circuit-generated witness. -/
theorem highBitLbuEvent_proverAssumptions (data : ProverData (ZMod p))
    (hint : ProverHint (ZMod p)) :
    ProverAssumptions (highBitLbuEvent.toLoadByteInputs (p := p)) data hint :=
  proverAssumptions_of_event highBitLbuEvent_wellFormed (Or.inr rfl) data hint

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .loadByte) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toLoadByteInputs
  padding :=
    { is_lb := 0
      is_lbu := 0
      state := zeroCPUStateCols
      adapter := zeroITypeReaderCols
      memory_access := zeroMemoryAccessCols
      offset_bit := #v[0, 0, 0]
      selected_limb := 0
      selected_limb_low_byte := 0
      selected_byte := 0
      msb := 0 }
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := by
    intro data hint
    unfold ProverAssumptions Inputs.op_b_val Inputs.op_c_imm isReal highByte
    memory_padding

end SP1Clean.LoadByteChip
