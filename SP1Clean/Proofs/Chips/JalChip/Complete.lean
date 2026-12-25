module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Arith
public import SP1Clean.Proofs.Chips.JalChip.Formal

/-! # Jal instruction inputs

`JTypeEvent.JalTargets` bounds the target and any enabled link address to three
16-bit limbs and requires a four-byte-aligned target. `TraceGen.populate_pcWord`
relates the generated additions to the event's target and link.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `Jal` chip's committed input row for one event — a **real** row (`is_real = 1`). Same three
fields as `UType`'s, minus the variant selector: the two chips share the whole `JTypeReader` block
and differ only in what the immediates mean. -/
@[expose] def JTypeEvent.toJalInputs (e : JTypeEvent) : JalChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := jTypeReaderCols e

lemma JTypeEvent.toJalInputs_state (e : JTypeEvent) :
    (e.toJalInputs (p := p)).state = cpuStateCols e.clk e.pc := rfl

lemma JTypeEvent.toJalInputs_adapter (e : JTypeEvent) :
    (e.toJalInputs (p := p)).adapter = jTypeReaderCols e := rfl

/-- The `Jal` chip's padding row: every column zero, `is_real = 0`. The two `value[3] = 0` conjuncts
the chip carries **ungated** hold on it, since a zero row's two `AddOperation` results are `0 + 0`
and `0 + 4`. -/
@[expose] def jalPaddingInputs : JalChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroJTypeReaderCols

end SP1Clean.TraceGen

namespace SP1Clean.JalChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The two witnessed target words

Both are `AddOperation.populate` at the built program-counter word, so both are built words of the
executor's own wrapping sums. -/

omit [Fact (2 ^ 24 < p)] in
/-- The released event enables its physical link addition exactly on a nonzero destination. -/
theorem linkGate_iff (e : JTypeEvent) :
    (e.toJalInputs (p := p)).is_real - (e.toJalInputs (p := p)).adapter.op_a_0 = 1 ↔ e.opA ≠ 0 := by
  change 1 - (jTypeReaderCols (p := p) e).op_a_0 = 1 ↔ _
  by_cases zero : e.opA = 0
  · simp [zero, jTypeReaderCols_op_a_0_eq_one zero]
  · simp [zero, jTypeReaderCols_op_a_0_eq_zero zero]

/-- The witnessed jump target of a built row is the built word of `pc + op_b`. -/
lemma jumpTargetWord_toJalInputs {e : JTypeEvent} (h : e.pc < 2 ^ 48) :
    jumpTargetWord (e.toJalInputs (p := p)) = Word.ofNat e.jalTarget := by
  rw [jumpTargetWord]
  simp only [JTypeEvent.toJalInputs_state, JTypeEvent.toJalInputs_adapter,
    jTypeReaderCols_op_b_imm]
  rw [populate_pcWord h, JTypeEvent.jalTarget]

/-- The witnessed link address of a built row is the built word of `pc + 4`. -/
lemma linkTargetWord_toJalInputs {e : JTypeEvent} (h : e.pc < 2 ^ 48) :
    linkTargetWord (e.toJalInputs (p := p)) = Word.ofNat ((e.pc + 4) % 2 ^ 64) := by
  rw [linkTargetWord]
  simp only [JTypeEvent.toJalInputs_state]
  rw [wordOfNat_four, populate_pcWord h]

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed `JAL` event with a legal target builds a row the honest prover can complete,
including `jal x0, imm`.**
Every conjunct of `JalChip.ProverAssumptions` at the built input row follows from
`JTypeEvent.WellFormedJal` together with `htgt : e.JalTargets`, with no residual side condition.

`htgt` is the one thing the J-type record cannot supply — see the module docstring.

The `data` and `hint` are arbitrary: `Jal`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : JTypeEvent} (h : e.WellFormedJal) (htgt : e.JalTargets)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toJalInputs (p := p)) data hint := by
  obtain ⟨htgt48, htgt4, hlink⟩ := htgt
  have hpc : e.pc < 2 ^ 48 := h.pc_lt
  refine ⟨Word.isU64_ofNat _, cpuStateCols_pcWord_isU64 e.clk e.pc, fun _ => Word.isU64_ofNat _,
    Or.inr rfl, ?_, cpuState_spec e.clk e.pc h.clk_mod _ _ _,
    registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt, ?_, ?_, ?_,
    fun _ => ⟨jTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩,
    fun _ => registerAccessCols_prevLow_val_lt _ _ _⟩
  · by_cases hzero : e.opA = 0
    · exact Or.inr ⟨rfl, jTypeReaderCols_op_a_0_eq_one hzero⟩
    · exact Or.inl (jTypeReaderCols_op_a_0_eq_zero hzero)
  -- the jump target is a program counter: 48 bits, so the committed high limb is zero
  · rw [jumpTargetWord_toJalInputs hpc]
    exact Word.ofNat_limb3_eq_zero htgt48
  -- The physical link addition is enabled only for a nonzero destination register.
  · intro enabled
    have bound := hlink ((linkGate_iff e).mp enabled)
    rw [linkTargetWord_toJalInputs hpc]
    exact Word.ofNat_limb3_eq_zero (by omega)
  -- and the jump target is 4-byte aligned — the `Range(value[0] / 4, 14)` byte pull
  · intro _
    rw [jumpTargetWord_toJalInputs hpc]
    simpa using wordOfNat_div_four_val_lt (p := p) (n := e.jalTarget) (sub := 0) (by omega)
      (by omega)

/-- A padding row has zero operands and jump target. Its link addition is disabled. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (jalPaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  refine ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl, Or.inl rfl,
    fun hr => absurd hr hne,
    fun hr => absurd hr hne, ?_, ?_, fun hr => absurd hr hne, fun hr => absurd hr hne,
    fun hr => absurd hr hne⟩ <;>
    simp [jumpTargetWord, linkTargetWord, jalPaddingInputs, zeroCPUStateCols,
      zeroJTypeReaderCols, AddOperation.populate]

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .jal) (ProverAssumptions (p := p)) where
  active := JTypeEvent.toJalInputs
  padding := jalPaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.JalChip
