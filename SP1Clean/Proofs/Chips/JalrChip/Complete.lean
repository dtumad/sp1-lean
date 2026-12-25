module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Arith
public import SP1Clean.Proofs.Chips.JalrChip.Formal

/-! # Jalr instruction inputs

The I-type adapter supplies the register base and the immediate. The generated
`lsb` cell records the low bit of their sum. `ITypeEvent.JalrTargets` checks alignment
after clearing that bit, as required by JALR.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `Jalr` chip's committed input row for one event — a **real** row (`is_real = 1`). The
`ITypeReader` block is the very one `Addi` and the memory chips build; `Jalr`'s jump base is the
`op_b` register read carried inside it. -/
@[expose] def ITypeEvent.toJalrInputs (e : ITypeEvent) : JalrChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e

lemma ITypeEvent.toJalrInputs_state (e : ITypeEvent) :
    (e.toJalrInputs (p := p)).state = cpuStateCols e.clk e.pc := rfl

lemma ITypeEvent.toJalrInputs_adapter (e : ITypeEvent) :
    (e.toJalrInputs (p := p)).adapter = iTypeReaderCols e := rfl

/-- The `Jalr` chip's padding row: every column zero, `is_real = 0` (same two ungated
`value[3] = 0` conjuncts as `Jal`). -/
@[expose] def jalrPaddingInputs : JalrChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroITypeReaderCols

end SP1Clean.TraceGen

namespace SP1Clean.JalrChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The witnessed words of a built row -/

omit [Fact p.Prime] [Fact (2 ^ 24 < p)] in
/-- The jump base of a built row is the built word of the `rs1` read. -/
lemma rs1WordI_toJalrInputs (e : ITypeEvent) :
    rs1WordI (e.toJalrInputs (p := p)) = Word.ofNat e.b := by
  rw [rs1WordI]
  simp only [ITypeEvent.toJalrInputs_adapter, iTypeReaderCols_op_b_memory,
    registerAccessCols_prev_value]
  exact Word.eta _

omit [Fact (2 ^ 24 < p)] in
/-- The released event enables its physical link addition exactly on a nonzero destination. -/
theorem linkGate_iff (e : ITypeEvent) :
    (e.toJalrInputs (p := p)).is_real - (e.toJalrInputs (p := p)).adapter.op_a_0 = 1 ↔ e.opA ≠ 0 := by
  change 1 - (iTypeReaderCols (p := p) e).op_a_0 = 1 ↔ _
  by_cases zero : e.opA = 0
  · simp [zero, iTypeReaderCols_op_a_0_eq_one zero]
  · simp [zero, iTypeReaderCols_op_a_0_eq_zero zero]

/-- The witnessed jump target of a built row is the built word of `rs1 + imm` — the **uncleared**
sum the chip's `AddOperation` computes. -/
lemma jumpTargetWord_toJalrInputs (e : ITypeEvent) :
    jumpTargetWord (e.toJalrInputs (p := p)) = Word.ofNat e.jalrTarget := by
  rw [jumpTargetWord, rs1WordI_toJalrInputs]
  simp only [ITypeEvent.toJalrInputs_adapter, iTypeReaderCols_op_c_imm]
  rw [populate_wordOfNat, ITypeEvent.jalrTarget]

/-- The witnessed link address of a built row is the built word of `pc + 4`. -/
lemma linkTargetWord_toJalrInputs {e : ITypeEvent} (h : e.pc < 2 ^ 48) :
    linkTargetWord (e.toJalrInputs (p := p)) = Word.ofNat ((e.pc + 4) % 2 ^ 64) := by
  rw [linkTargetWord]
  simp only [ITypeEvent.toJalrInputs_state]
  rw [wordOfNat_four, populate_pcWord h]

/-- The committed `lsb` witness of a built row is the target's own low bit. -/
lemma lsbBit_toJalrInputs (e : ITypeEvent) :
    lsbBit (e.toJalrInputs (p := p)) = ((e.jalrTarget % 2 : ℕ) : ZMod p) := by
  rw [lsbBit, jumpTargetWord_toJalrInputs, Word.val_ofNat_limb0,
    Nat.mod_mod_of_dvd _ (by norm_num : (2 : ℕ) ∣ 2 ^ 16)]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed `JALR` event with a legal target builds a row the honest prover can complete.**
Every conjunct of `JalrChip.ProverAssumptions` at the built input row follows from
`ITypeEvent.WellFormedJalr` together with `htgt : e.JalrTargets`, including the
`jalr x0, rs1, imm` form, with no residual side condition.

The `data` and `hint` are arbitrary: `Jalr`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : ITypeEvent} (h : e.WellFormedJalr) (htgt : e.JalrTargets)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toJalrInputs (p := p)) data hint := by
  obtain ⟨htgt48, htgt4, hlink⟩ := htgt
  have hpc : e.pc < 2 ^ 48 := h.pc_lt
  refine ⟨Word.isU64_ofNat _, ?_, cpuStateCols_pcWord_isU64 e.clk e.pc,
    fun _ => Word.isU64_ofNat _, Or.inr rfl, ?_,
    cpuState_spec e.clk e.pc h.clk_mod _ _ _,
    registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt,
    registerAccessCols_spec_opB h.clk_mod h.prevTsB_lt, ?_, ?_, ?_,
    fun _ => ⟨iTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩,
    fun _ => ⟨registerAccessCols_prevLow_val_lt _ _ _, registerAccessCols_prevLow_val_lt _ _ _⟩⟩
  -- the `rs1` operand word, spelled limb by limb in the contract
  · show Word.isU64 (rs1WordI (e.toJalrInputs (p := p)))
    rw [rs1WordI_toJalrInputs]
    exact Word.isU64_ofNat _
  -- real JALR rows may either write an ordinary destination or discard the link at x0
  · by_cases hzero : e.opA = 0
    · exact Or.inr ⟨rfl, iTypeReaderCols_op_a_0_eq_one hzero⟩
    · exact Or.inl (iTypeReaderCols_op_a_0_eq_zero hzero)
  -- the uncleared jump target is a program counter: 48 bits, so its committed high limb is zero
  · rw [jumpTargetWord_toJalrInputs]
    exact Word.ofNat_limb3_eq_zero htgt48
  -- The physical link addition is enabled only for a nonzero destination register.
  · intro enabled
    have bound := hlink ((linkGate_iff e).mp enabled)
    rw [linkTargetWord_toJalrInputs hpc]
    exact Word.ofNat_limb3_eq_zero (by omega)
  -- and the **cleared** target is 4-byte aligned — the `Range((value[0] - lsb) / 4, 14)` byte pull
  · intro _
    rw [jumpTargetWord_toJalrInputs, lsbBit_toJalrInputs]
    exact wordOfNat_div_four_val_lt (p := p) (n := e.jalrTarget) (sub := e.jalrTarget % 2)
      (by omega) htgt4

/-- A padding row has zero operands and jump target. Its link addition is disabled. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (jalrPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  refine ⟨hzero, hzero, hzero, fun hr => absurd hr hne, Or.inl rfl, Or.inl rfl,
    fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne, ?_, ?_,
    fun hr => absurd hr hne, fun hr => absurd hr hne, fun hr => absurd hr hne⟩ <;>
    simp [jumpTargetWord, linkTargetWord, rs1WordI, jalrPaddingInputs, zeroCPUStateCols,
      zeroITypeReaderCols, zeroAccessCols, AddOperation.populate]

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .jalr) (ProverAssumptions (p := p)) where
  active := ITypeEvent.toJalrInputs
  padding := jalrPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.JalrChip
