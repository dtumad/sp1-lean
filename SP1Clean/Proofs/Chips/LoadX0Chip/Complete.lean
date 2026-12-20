module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.LoadX0Chip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # LoadX0 instruction inputs

`MemoryEvent.WellFormedX0` supplies an immutable zero-register read when a load
discards its result. `MemoryEvent.IsLoad` pairs each of the seven load opcodes with
its alignment condition. The row commits the corresponding selectors.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `LoadX0` chip's committed input row for one event — a **real** row. The seven selectors are
read off the event's opcode discriminant (`Opcode::{LB,LBU,LH,LHU,LW,LWU,LD}` =
`29,32,30,33,31,34,35`), and the three offset bits are the address's low three bits. -/
@[expose] def MemoryEvent.toLoadX0Inputs (e : MemoryEvent) : LoadX0Chip.Inputs (ZMod p) where
  is_lb := if e.opcode = 29 then 1 else 0
  is_lbu := if e.opcode = 32 then 1 else 0
  is_lh := if e.opcode = 30 then 1 else 0
  is_lhu := if e.opcode = 33 then 1 else 0
  is_lw := if e.opcode = 31 then 1 else 0
  is_lwu := if e.opcode = 34 then 1 else 0
  is_ld := if e.opcode = 35 then 1 else 0
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)
  offset_bit := #v[((e.addr % 2 : ℕ) : ZMod p), ((memLimbIndex e.addr % 2 : ℕ) : ZMod p),
                   ((memLimbIndex e.addr / 2 : ℕ) : ZMod p)]

private lemma MemoryEvent.toLoadX0Inputs_offset_bit_zero (e : MemoryEvent) :
    (e.toLoadX0Inputs (p := p)).offset_bit[0] = ((e.addr % 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadX0Inputs_offset_bit_one (e : MemoryEvent) :
    (e.toLoadX0Inputs (p := p)).offset_bit[1] = ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) := rfl

private lemma MemoryEvent.toLoadX0Inputs_offset_bit_two (e : MemoryEvent) :
    (e.toLoadX0Inputs (p := p)).offset_bit[2] = ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) := rfl

end SP1Clean.TraceGen

namespace SP1Clean.LoadX0Chip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- **A well-formed `x0`-destination load event builds a row the honest prover can complete.**
`hload` says which of the seven loads it is, and supplies that variant's alignment. -/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormedX0) (hload : e.IsLoad)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toLoadX0Inputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  have haddr64 : (Word.toNat (e.toLoadX0Inputs (p := p)).op_b_val
      + Word.toNat (e.toLoadX0Inputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr :=
    addr_eq h.b_lt h.imm_lt
  have haddr48 : (Word.toNat (e.toLoadX0Inputs (p := p)).op_b_val
      + Word.toNat (e.toLoadX0Inputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  have hidx : memLimbIndex e.addr < 4 := memLimbIndex_lt _
  have hone : (e.toLoadX0Inputs (p := p)).adapter.op_a_0 = 1 :=
    iTypeReaderCols_op_a_0_eq_one h.opA_eq_zero
  -- the seven-way variant split: the row is real, and each variant's own offset gates hold
  have hbranch : isReal (e.toLoadX0Inputs (p := p)) = 1
      ∧ (e.toLoadX0Inputs (p := p)).is_ld * (e.toLoadX0Inputs (p := p)).offset_bit[2] = 0
      ∧ ((e.toLoadX0Inputs (p := p)).is_lw + (e.toLoadX0Inputs (p := p)).is_lwu
          + (e.toLoadX0Inputs (p := p)).is_ld) * (e.toLoadX0Inputs (p := p)).offset_bit[1] = 0
      ∧ ((e.toLoadX0Inputs (p := p)).is_lh + (e.toLoadX0Inputs (p := p)).is_lhu
          + (e.toLoadX0Inputs (p := p)).is_lw + (e.toLoadX0Inputs (p := p)).is_lwu
          + (e.toLoadX0Inputs (p := p)).is_ld)
        * (e.toLoadX0Inputs (p := p)).offset_bit[0] = 0 := by
    rcases hload with (hop | hop) | ⟨(hop | hop), ha⟩ | ⟨(hop | hop), ha⟩ | ⟨hop, ha⟩ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [isReal, MemoryEvent.toLoadX0Inputs_offset_bit_zero,
          MemoryEvent.toLoadX0Inputs_offset_bit_one, MemoryEvent.toLoadX0Inputs_offset_bit_two,
          show (e.toLoadX0Inputs (p := p)).is_lb = if e.opcode = 29 then 1 else 0 from rfl,
          show (e.toLoadX0Inputs (p := p)).is_lbu = if e.opcode = 32 then 1 else 0 from rfl,
          show (e.toLoadX0Inputs (p := p)).is_lh = if e.opcode = 30 then 1 else 0 from rfl,
          show (e.toLoadX0Inputs (p := p)).is_lhu = if e.opcode = 33 then 1 else 0 from rfl,
          show (e.toLoadX0Inputs (p := p)).is_lw = if e.opcode = 31 then 1 else 0 from rfl,
          show (e.toLoadX0Inputs (p := p)).is_lwu = if e.opcode = 34 then 1 else 0 from rfl,
          show (e.toLoadX0Inputs (p := p)).is_ld = if e.opcode = 35 then 1 else 0 from rfl,
          hop, memLimbIndex] <;>
        first
          | (rw [show e.addr % 2 = 0 from by omega]; norm_num)
          | (rw [show e.addr % 8 / 2 % 2 = 0 from by omega]; norm_num)
          | (rw [show e.addr % 8 / 2 / 2 = 0 from by omega]; norm_num)
          | norm_num
  -- every variant selector is built by an `if`, hence binary
  have hbin : ∀ k : ℕ, ((if e.opcode = k then (1 : ZMod p) else 0) = 0
      ∨ (if e.opcode = k then (1 : ZMod p) else 0) = 1) := by
    intro k
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, ?_, ?_, ?_, Word.isU64_ofNat _,
    hbin 29, hbin 32, hbin 30, hbin 33, hbin 31, hbin 34, hbin 35, Or.inr hbranch.1,
    hbranch.2.1, hbranch.2.2.1, hbranch.2.2.2, ?_, ?_,
    cpuState_spec e.clk e.pc h.clk_mod _ _ _,
    memoryAccess_spec h.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReaderImmutable_spec_x0 h.clk_mod h.opA_eq_zero h.prevA_eq_zero h.prevTsA_lt
      h.prevTsB_lt _ _ _ _⟩
  -- the address fits in 48 bits and is above the reserved page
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
  · show ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) = 0 ∨ ((memLimbIndex e.addr % 2 : ℕ) : ZMod p) = 1
    rcases (by omega : memLimbIndex e.addr % 2 = 0 ∨ memLimbIndex e.addr % 2 = 1) with hb | hb
    · exact Or.inl (by rw [hb, Nat.cast_zero])
    · exact Or.inr (by rw [hb, Nat.cast_one])
  · show ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) = 0 ∨ ((memLimbIndex e.addr / 2 : ℕ) : ZMod p) = 1
    rcases (by omega : memLimbIndex e.addr / 2 = 0 ∨ memLimbIndex e.addr / 2 = 1) with hb | hb
    · exact Or.inl (by rw [hb, Nat.cast_zero])
    · exact Or.inr (by rw [hb, Nat.cast_one])
  -- the destination-zero flag *is* the row selector: `op_a_0 = is_real = 1` on a real `x0` row
  · rw [hbranch.1, hone]; simp
  · rw [hbranch.1]; simp

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .loadX0) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toLoadX0Inputs
  padding :=
    { is_lb := 0
      is_lbu := 0
      is_lh := 0
      is_lhu := 0
      is_lw := 0
      is_lwu := 0
      is_ld := 0
      state := zeroCPUStateCols
      adapter := zeroITypeReaderCols
      memory_access := zeroMemoryAccessCols
      offset_bit := #v[0, 0, 0] }
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := by
    intro data hint
    unfold ProverAssumptions Inputs.op_b_val Inputs.op_c_imm isReal
    memory_padding

end SP1Clean.LoadX0Chip
