module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Readers
public import SP1Clean.Proofs.Chips.UTypeChip.Formal

/-! # UType instruction inputs

The opcode determines `is_auipc`. `JTypeEvent.UTypeImm` connects the source
word to a 20-bit immediate shifted left by 12 and sign-extended to 64 bits. When
the destination is `x0`, the builder sets `op_a_0` and supplies a zero result.
-/

public section

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `UType` chip's committed input row for one event — a **real** row (`is_real = 1`). The
extra committed column beyond the two shared blocks is the variant selector, read off the event's
own opcode discriminant (`Opcode::AUIPC = 48`, `Opcode::LUI = 49`; the chip's `Spec` recombines it
as `is_auipc * 48 + (1 - is_auipc) * 49`). -/
@[expose] def JTypeEvent.toUTypeInputs (e : JTypeEvent) : UTypeChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := jTypeReaderCols e
  is_auipc := if e.opcode = 48 then 1 else 0

lemma JTypeEvent.toUTypeInputs_is_auipc (e : JTypeEvent) :
    (e.toUTypeInputs (p := p)).is_auipc = if e.opcode = 48 then 1 else 0 := rfl

lemma JTypeEvent.toUTypeInputs_adapter (e : JTypeEvent) :
    (e.toUTypeInputs (p := p)).adapter = jTypeReaderCols e := rfl

/-- The `UType` chip's padding row: every column zero, `is_real = 0` (so `is_auipc = 0`, the LUI
form — and the decode relation the chip's `ProverAssumptions` carries **ungated** holds on it,
since `RV64.lui 0 = 0` is the zero word's value). -/
@[expose] def uTypePaddingInputs : UTypeChip.Inputs (ZMod p) where
  is_real := 0
  state := zeroCPUStateCols
  adapter := zeroJTypeReaderCols
  is_auipc := 0

end SP1Clean.TraceGen

namespace SP1Clean.UTypeChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The U-type immediate, limb by limb

`luiImmNat imm` is `imm <<< 12` sign-extended to 64 bits. Its four committed u16 limbs are
`[(imm % 16) * 4096, imm / 16, s, s]` with the sign fill `s = 0` or `65535` — the exact shape
`toBitVec64_signExtend_word` (the ADDW/SUBW keystone) consumes, which is why this file needs no
bit-level reasoning of its own. -/

omit [Fact p.Prime] [Fact (2 ^ 24 < p)] in
/-- The four little-endian u16 limbs of `luiImmNat imm`, as `ℕ` residues. The low two carry the
shifted immediate and the high two are the sign fill, `65535` exactly when the U-immediate's top
bit is set (`imm ≥ 2 ^ 19`). -/
private lemma luiImmNat_limbs {imm : ℕ} (h : imm < 2 ^ 20) :
    luiImmNat imm % 2 ^ 16 = imm % 16 * 4096 ∧
      luiImmNat imm / 2 ^ 16 % 2 ^ 16 = imm / 16 ∧
      luiImmNat imm / 2 ^ 32 % 2 ^ 16 = (if imm < 2 ^ 19 then 0 else 65535) ∧
      luiImmNat imm / 2 ^ 48 % 2 ^ 16 = (if imm < 2 ^ 19 then 0 else 65535) := by
  rw [luiImmNat]
  split_ifs with hs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

omit [Fact p.Prime] in
/-- The committed limb values of the built immediate word, as `ℕ`. -/
lemma luiWord_val {imm : ℕ} (h : imm < 2 ^ 20) :
    (Word.ofNat (p := p) (luiImmNat imm))[0].val = imm % 16 * 4096 ∧
      (Word.ofNat (p := p) (luiImmNat imm))[1].val = imm / 16 ∧
      (Word.ofNat (p := p) (luiImmNat imm))[2].val = (if imm < 2 ^ 19 then 0 else 65535) ∧
      (Word.ofNat (p := p) (luiImmNat imm))[3].val = (if imm < 2 ^ 19 then 0 else 65535) := by
  have hp : 2 ^ 24 < p := Fact.out
  obtain ⟨h0, h1, h2, h3⟩ := luiImmNat_limbs h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Word.ofNat, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ]
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega

/-- **The decode relation, proved.** The word the builder commits for a U-type row's `op_b` is the
64-bit value of `RV64.lui` at the row's own 20-bit immediate. Reduced to the project's
sign-extension keystone `toBitVec64_signExtend_word`: the low two limbs are the 32-bit value
`imm ++ 0#12`, and the high two are its sign fill. -/
theorem toBitVec64_luiImmNat {imm : ℕ} (h : imm < 2 ^ 20) :
    Word.toBitVec64 (Word.ofNat (p := p) (luiImmNat imm)) = RV64.lui (BitVec.ofNat 20 imm) := by
  obtain ⟨hv0, hv1, -, -⟩ := luiWord_val (p := p) h
  obtain ⟨-, -, hn2, hn3⟩ := luiImmNat_limbs h
  -- the two high limbs, as casts of their `ℕ` residues (a projection of the builder)
  have hc2 : (Word.ofNat (p := p) (luiImmNat imm))[2]
      = ((luiImmNat imm / 2 ^ 32 % 2 ^ 16 : ℕ) : ZMod p) := rfl
  have hc3 : (Word.ofNat (p := p) (luiImmNat imm))[3]
      = ((luiImmNat imm / 2 ^ 48 % 2 ^ 16 : ℕ) : ZMod p) := rfl
  have hzero : ((0x0 : BitVec 12)).toNat = 0 := rfl
  have hX : ((BitVec.ofNat 20 imm) ++ (0x0 : BitVec 12)).toNat
      = (Word.ofNat (p := p) (luiImmNat imm))[0].val
        + (Word.ofNat (p := p) (luiImmNat imm))[1].val * 2 ^ 16 := by
    rw [hv0, hv1, BitVec.toNat_append, hzero, Nat.or_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
    omega
  rw [RV64.lui]
  refine toBitVec64_signExtend_word _ _ (if imm < 2 ^ 19 then (0 : ZMod p) else 1)
    (by omega) (by omega) ?_ ?_ ?_ hX
  · rw [hv1]
    split_ifs <;> first | rfl | omega
  · rw [hc2, hn2]
    split_ifs <;> push_cast <;> ring
  · rw [hc3, hn3]
    split_ifs <;> push_cast <;> ring

omit [Fact p.Prime] in
/-- **`immOf` inverts the builder.** The chip's immediate extractor — the high 20 bits of the
committed 32-bit immediate, read off limbs `0` and `1` — recovers the event's own U-immediate. -/
theorem immOf_jTypeReaderCols {e : JTypeEvent} {imm : ℕ} (h : imm < 2 ^ 20)
    (he : e.immB = luiImmNat imm) :
    immOf (jTypeReaderCols (p := p) e) = BitVec.ofNat 20 imm := by
  obtain ⟨hv0, hv1, -, -⟩ := luiWord_val (p := p) h
  rw [immOf, jTypeReaderCols_op_b_imm, he]
  congr 1
  rw [hv0, hv1]
  omega

/-! ## The chip's honest-prover contract on a built row -/

/--
**A well-formed, U-decoded trace event builds a row the honest prover can complete.** Every
conjunct of `UTypeChip.ProverAssumptions` at the built input row follows from
`JTypeEvent.WellFormedUType` together with `hdec : e.UTypeImm`, including `rd = x0`, with no
residual side condition.

`hdec` is the one thing the J-type record cannot supply — see the module docstring.

The `data` and `hint` are arbitrary: `UType`'s prover contract reads neither.
-/
theorem proverAssumptions_of_event {e : JTypeEvent} (h : e.WellFormedUType) (hdec : e.UTypeImm)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toUTypeInputs (p := p)) data hint := by
  obtain ⟨imm, himm, he⟩ := hdec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the committed immediate word, and the program counter as a word: both built limb-wise
  · exact Word.isU64_ofNat _
  · exact cpuStateCols_pcWord_isU64 e.clk e.pc
  -- the value the `op_a` write displaces
  · exact fun _ => Word.isU64_ofNat _
  -- the row is real
  · exact Or.inr rfl
  -- the variant selector is built from the event's opcode discriminant, hence binary
  · rw [JTypeEvent.toUTypeInputs_is_auipc]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- exact destination form: ordinary write, or a real x0 row with the zeroing flag on
  · by_cases hzero : e.opA = 0
    · exact Or.inr ⟨rfl, jTypeReaderCols_op_a_0_eq_one hzero⟩
    · exact Or.inl (jTypeReaderCols_op_a_0_eq_zero hzero)
  -- the shared reader contracts: the state block, then the single register access
  · exact cpuState_spec e.clk e.pc h.clk_mod _ _ _
  · exact registerAccessCols_spec_opA h.clk_mod h.prevTsA_lt
  -- the decode relation: proved from the event's U-immediate, not assumed
  · rw [JTypeEvent.toUTypeInputs_adapter, immOf_jTypeReaderCols himm he, jTypeReaderCols_op_b_imm,
      he]
    exact toBitVec64_luiImmNat himm
  -- the decode bounds the Program-bus fetch carries
  · exact fun _ => ⟨jTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩
  -- G1: the pulled prior record's 24-bit access clock
  · exact fun _ => registerAccessCols_prevLow_val_lt _ _ _

/-- **A padding row satisfies the same contract.** `is_real = 0` makes every gated conjunct
vacuous; what survives is the two `isU64`s, the two zero flags, and — because it is stated
**ungated** — the decode relation, which the zero row satisfies as `RV64.lui 0 = 0`. -/
theorem proverAssumptions_padding (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (uTypePaddingInputs (p := p)) data hint := by
  have hzero := Word.isU64_zero (p := p)
  have hne : ¬((0 : ZMod p) = 1) := zero_ne_one
  have hword : Word.ofNat (p := p) (luiImmNat 0) = (#v[0, 0, 0, 0] : Word (ZMod p)) := by
    simp [Word.ofNat, luiImmNat]
  have himmOf : immOf (zeroJTypeReaderCols (p := p)) = BitVec.ofNat 20 0 := by
    rw [immOf]
    simp [zeroJTypeReaderCols]
  have hlui : Word.toBitVec64 (#v[0, 0, 0, 0] : Word (ZMod p))
      = RV64.lui (immOf (zeroJTypeReaderCols (p := p))) := by
    rw [himmOf, ← hword]
    exact toBitVec64_luiImmNat (p := p) (by norm_num)
  exact ⟨hzero, hzero, fun hr => absurd hr hne, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    fun hr => absurd hr hne, fun hr => absurd hr hne, hlui, fun hr => absurd hr hne,
    fun hr => absurd hr hne⟩

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .uType) (ProverAssumptions (p := p)) where
  active := JTypeEvent.toUTypeInputs
  padding := uTypePaddingInputs
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := proverAssumptions_padding

end SP1Clean.UTypeChip
