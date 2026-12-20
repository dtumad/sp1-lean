module

public import SP1Clean.Semantics.ISA.MemoryDecode

/-! # Recovering arithmetic and control instructions from committed rows

Inversion recovers operands from the row projection. Each `decodes` lemma
lifts the result to the same fetched word in every configured Sail state.
-/

@[expose] public section

open Clean

open LeanRV64D
namespace SP1Clean.Semantics

open Sail LeanRV64D LeanRV64D.Functions
open SP1Clean.ProgramChip (ProgramRow)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The cleared immediate flag and register opcode recover the operation and register indices.
Splitting the projection avoids enumerating the full Sail instruction type. -/
theorem instrToProgramRow_inv_rtype {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (op : rop) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((ropToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .RTYPE (rs2, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    have hz : (ropToOpcode op').toNat = (ropToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases op <;> decide)
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)

/-- Identify the word-sized register operation and recover its three registers. -/
theorem instrToProgramRow_inv_rtypew {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (op : ropw) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((ropwToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .RTYPEW (rs2, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i rs2 rs1 rd op'
    have hz : (ropwToOpcode op').toNat = (ropwToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases op <;> decide)
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)
  · rename_i rs2 rs1 rd isU
    exact absurd (opcodeCast_inj hop) (by cases isU <;> cases op <;> decide)

/-- The immediate flag excludes register operations with the same opcode. Recover the
source register, destination and sign-extended operand. -/
theorem instrToProgramRow_inv_itype {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (op : iop)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((iopToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs1 rd : regidx), i = .ITYPE (imm, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    have hz : (iopToOpcode op').toNat = (iopToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨imm, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> cases op <;>
        (simp only [loadOpcode, iopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by cases op <;>
        (simp only [storeOpcode, iopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)

/-- **The 64-bit shift-immediate decode inversion.** The normalized shift opcode together with
`imm_c = 1` distinguishes `.SHIFTIOP` from the register shift carrying the same opcode. -/
theorem instrToProgramRow_inv_shiftitype {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (op : sop)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((sopToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (shamt : BitVec 6) (rs1 rd : regidx), i = .SHIFTIOP (shamt, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (shamt.setWidth 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> cases op <;>
        (simp only [loadOpcode, sopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by cases op <;>
        (simp only [storeOpcode, sopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    have hz : (sopToOpcode op').toNat = (sopToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨shamt, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)

/-- **The word shift-immediate decode inversion.** As above for `.SHIFTIWOP` and its five-bit
shift amount. -/
theorem instrToProgramRow_inv_shiftiwtype {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (op : sopw)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((sopwToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (shamt : BitVec 5) (rs1 rd : regidx), i = .SHIFTIWOP (shamt, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (shamt.setWidth 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> cases op <;>
        (simp only [loadOpcode, sopwToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by cases op <;>
        (simp only [storeOpcode, sopwToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i shamt rs1 rd op'
    have hz : (sopwToOpcode op').toNat = (sopwToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨shamt, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)

/-- Recover the sign-extended immediate and register indices for ADDIW. -/
theorem instrToProgramRow_inv_addiw {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((Opcode.ADDW).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs1 rd : regidx), i = .ADDIW (imm, rs1, rd) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> (simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rs1 rd
    exact ⟨imm, rs1, rd, rfl, rfl, rfl, rfl⟩

/-- **The U-type decode inversion.** LUI/AUIPC are their own opcodes (`uopToOpcode`, image
`{48,49}`), committed with `imm_c = 1` and `op_b = op_c = Word.ofBitVec64 ((imm.signExtend 64) <<< 12)`
(both immediates). So `(opcode, imm_c = 1)` pins the `.UTYPE` arm: `imm_c = 1` kills the R-shaped
arms, and opcode `LUI`/`AUIPC` (disjoint from every other immediate-shaped arm's opcode) rules out
the rest. Returns the shifted-immediate `op_b` encoding (which `immOf`/`decodesUType` invert). -/
theorem instrToProgramRow_inv_utype {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (op : uop) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((uopToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 20) (rd : regidx), i = .UTYPE (imm, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = Word.ofBitVec64 ((imm.signExtend 64) <<< 12) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd op'
    have hz : (uopToOpcode op').toNat = (uopToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨imm, rd, rfl, rfl, rfl⟩
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> cases op <;> (simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by cases op <;> (simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)

/-- A register opcode and a cleared immediate flag recover the same instruction in every configured state. -/
theorem decodesRType {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : rop)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((ropToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_rtype op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- Recover the word-sized register instruction in every configured state. -/
theorem decodesRTypew {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : ropw)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((ropwToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.RTYPEW (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_rtypew op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- Recover the immediate instruction with its original twelve-bit operand in every configured state. -/
theorem decodesIType {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : iop)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((iopToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.ITYPE (imm, .Regidx rs1, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_itype op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- The configured-state decode producer for 64-bit shift-immediate instructions. -/
theorem decodesShiftIType {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : sop)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((sopToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (shamt : BitVec 6) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (shamt.setWidth 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨shamt, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_shiftitype op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, shamt, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- The configured-state decode producer for word shift-immediate instructions. -/
theorem decodesShiftIWType {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : sopw)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((sopwToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (shamt : BitVec 5) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.SHIFTIWOP (shamt, .Regidx rs1, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (shamt.setWidth 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨shamt, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_shiftiwtype op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, shamt, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- Recover the ADDIW instruction in every configured state. -/
theorem decodesADDIW {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row)
    (hop : row.opcode = ((Opcode.ADDW).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.ADDIW (imm, .Regidx rs1, .Regidx rd)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_addiw (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- A U-type instruction stores the low four bits of its immediate in the high end
of the first limb and the other sixteen bits in the second limb. -/
theorem decode_u_immediate (imm : BitVec 20) :
    let w := Word.ofBitVec64 (p := p) ((imm.signExtend 64) <<< 12)
    BitVec.ofNat 20 (w[0].val / 4096 + w[1].val * 16) = imm := by
  dsimp only
  simp only [Word.ofBitVec64_eq_limbs, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ]
  have hp : (2:ℕ) ^ 17 < p := Fact.out
  have hlt : ∀ w : BitVec 16, (w.toNat : ZMod p).val = w.toNat := fun w => by
    rw [ZMod.val_natCast_of_lt]; exact lt_trans w.isLt (by omega)
  rw [hlt, hlt]
  have himm : imm.toNat < 2 ^ 20 := imm.isLt
  have key : (BitVec.extractLsb' 0 16 (BitVec.signExtend 64 imm <<< 12)).toNat / 4096 +
      (BitVec.extractLsb' 16 16 (BitVec.signExtend 64 imm <<< 12)).toNat * 16 = imm.toNat := by
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_signExtend,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    split <;> omega
  rw [key]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

/-- A committed U-type operand determines the entire immediate. -/
theorem sext20shl12_word_inj (a b : BitVec 20)
    (h : Word.ofBitVec64 ((a.signExtend 64) <<< 12)
      = Word.ofBitVec64 ((b.signExtend 64) <<< 12 : BitVec 64) (p := p)) :
    a = b := by
  have left := decode_u_immediate (p := p) a
  rw [h] at left
  exact left.symm.trans (decode_u_immediate b)

/-- Recover the upper immediate and destination in every configured state. -/
theorem decodesUType {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : uop)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((uopToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 20) (rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.UTYPE (imm, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = Word.ofBitVec64 ((imm.signExtend 64) <<< 12) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rdr, rfl, ha, hb⟩ :=
    instrToProgramRow_inv_utype op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rd, hfetch, hrun, ha, hb⟩

/-- Recover the JAL displacement and link register. -/
theorem instrToProgramRow_inv_jal {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((Opcode.JAL).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 21) (rd : regidx), i = .JAL (imm, rd) ∧
      row.op_a = regidxVal rd ∧ row.op_b = Word.ofBitVec64 (imm.signExtend 64)
      ∧ row.op_c = #v[0, 0, 0, 0] := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rd
    exact ⟨imm, rd, rfl, rfl, rfl, rfl⟩
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> (simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by decide)

/-- Recover the JAL instruction in every configured state. -/
theorem decodesJal {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row)
    (hop : row.opcode = ((Opcode.JAL).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 21) (rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.JAL (imm, .Regidx rd)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = Word.ofBitVec64 (imm.signExtend 64) ∧
      row.op_c = #v[0, 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_jal (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rd, hfetch, hrun, ha, hb, hc⟩

/-- Recover the JALR displacement, source and link register. -/
theorem instrToProgramRow_inv_jalr {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((Opcode.JALR).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs1 rd : regidx), i = .JALR (imm, rs1, rd) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by decide)
  · rename_i imm rs1 rd
    exact ⟨imm, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> (simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by decide)

/-- Recover the JALR instruction in every configured state. -/
theorem decodesJalr {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row)
    (hop : row.opcode = ((Opcode.JALR).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.JALR (imm, .Regidx rs1, .Regidx rd)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_jalr (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-! ## Division and remainder -/

/-- The DIV/DIVU decode inversion (R-type shape, opcode `if isU then DIVU else DIV`, imm_c = 0). -/
theorem instrToProgramRow_inv_div {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (isU : Bool) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = (((if isU then Opcode.DIVU else Opcode.DIV)).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .DIV (rs2, rs1, rd, isU) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    obtain rfl : isU' = isU := by
      have hz := opcodeCast_inj hop
      cases isU' <;> cases isU <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)

/-- The REM/REMU decode inversion (R-type shape, opcode `if isU then REMU else REM`, imm_c = 0). -/
theorem instrToProgramRow_inv_rem {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (isU : Bool) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = (((if isU then Opcode.REMU else Opcode.REM)).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .REM (rs2, rs1, rd, isU) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    obtain rfl : isU' = isU := by
      have hz := opcodeCast_inj hop
      cases isU' <;> cases isU <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)

/-- The DIVW/DIVUW decode inversion (R-type shape, opcode `if isU then DIVUW else DIVW`, imm_c =
0). -/
theorem instrToProgramRow_inv_divw {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (isU : Bool) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = (((if isU then Opcode.DIVUW else Opcode.DIVW)).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .DIVW (rs2, rs1, rd, isU) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    obtain rfl : isU' = isU := by
      have hz := opcodeCast_inj hop
      cases isU' <;> cases isU <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)

/-- The REMW/REMUW decode inversion (R-type shape, opcode `if isU then REMUW else REMW`, imm_c =
0). -/
theorem instrToProgramRow_inv_remw {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (isU : Bool) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = (((if isU then Opcode.REMUW else Opcode.REMW)).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .REMW (rs2, rs1, rd, isU) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> cases isU <;> decide)
  · rename_i rs2 rs1 rd isU'
    obtain rfl : isU' = isU := by
      have hz := opcodeCast_inj hop
      cases isU' <;> cases isU <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩

/-- ∀-configured-state DIV/DIVU decode producer (mirrors `decodesRType`). -/
theorem decodesDiv {prog : GuestProgram} {row : ProgramRow (ZMod p)} (isU : Bool)
    (h : decodedInROM prog row)
    (hop : row.opcode = (((if isU then Opcode.DIVU else Opcode.DIV)).toNat : ZMod p))
    (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, isU)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_div isU (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- ∀-configured-state REM/REMU decode producer. -/
theorem decodesRem {prog : GuestProgram} {row : ProgramRow (ZMod p)} (isU : Bool)
    (h : decodedInROM prog row)
    (hop : row.opcode = (((if isU then Opcode.REMU else Opcode.REM)).toNat : ZMod p))
    (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, isU)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_rem isU (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- ∀-configured-state DIVW/DIVUW decode producer. -/
theorem decodesDivw {prog : GuestProgram} {row : ProgramRow (ZMod p)} (isU : Bool)
    (h : decodedInROM prog row)
    (hop : row.opcode = (((if isU then Opcode.DIVUW else Opcode.DIVW)).toNat : ZMod p))
    (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.DIVW (.Regidx rs2, .Regidx rs1, .Regidx rd, isU)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_divw isU (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- ∀-configured-state REMW/REMUW decode producer. -/
theorem decodesRemw {prog : GuestProgram} {row : ProgramRow (ZMod p)} (isU : Bool)
    (h : decodedInROM prog row)
    (hop : row.opcode = (((if isU then Opcode.REMUW else Opcode.REMW)).toNat : ZMod p))
    (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.REMW (.Regidx rs2, .Regidx rs1, .Regidx rd, isU)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_remw isU (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-! ## Multiplication -/

/-- Recover the multiplication operands and opcode before using canonicity. -/
private theorem project_mul {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (op : mul_op)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((mulOpToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ (rs2 rs1 rd : regidx) (m : mul_op), i = .MUL (rs2, rs1, rd, m) ∧
      (mulOpToOpcode m).toNat = (mulOpToOpcode op).toNat ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide))
  · rename_i rs2 rs1 rd m
    exact ⟨rs2, rs1, rd, m, rfl, opcodeCast_inj hop, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd
    exact absurd (opcodeCast_inj hop)
      (by rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop)
      (by cases isU' <;> (rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide))
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop)
      (by cases isU' <;> (rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide))
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop)
      (by cases isU' <;> (rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide))
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop)
      (by cases isU' <;> (rcases op with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide))

/-- Recover the multiply operands when the raw opcode uniquely determines the operation. -/
theorem instrToProgramRow_inv_mul {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (op : mul_op)
    (hpin : ∀ op' : mul_op, (mulOpToOpcode op').toNat = (mulOpToOpcode op).toNat → op' = op)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((mulOpToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .MUL (rs2, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  obtain ⟨rs2, rs1, rd, m, rfl, opcode, fields⟩ := project_mul op h hop himm
  obtain rfl := hpin m opcode
  exact ⟨rs2, rs1, rd, rfl, fields⟩

/-- The MULW decode inversion (R-type shape, opcode `MULW`, imm_c = 0).  No `mul_op`, so the
instruction is fully fixed (no pin needed). -/
theorem instrToProgramRow_inv_mulw {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((Opcode.MULW).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .MULW (rs2, rs1, rd) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm one_ne_zero))
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i rs2 rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> decide)
  · rename_i rs2 rs1 rd m
    exact absurd (opcodeCast_inj hop)
      (by rcases m with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide)
  · rename_i rs2 rs1 rd
    exact ⟨rs2, rs1, rd, rfl, rfl, rfl, rfl⟩
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> decide)
  · rename_i rs2 rs1 rd isU'
    exact absurd (opcodeCast_inj hop) (by cases isU' <;> decide)

/-! ## Canonical multiplication operands -/

/-- `mulOpToOpcode` is injective **on the canonical records** (globally 4-to-1 at MUL, 2-to-1 at
MULHSU — this is the fact the guard buys). -/
theorem mulOp_canonical_inj (m op : mul_op) (hm : mulOpCanonical m = true)
    (hop : mulOpCanonical op = true)
    (h : (mulOpToOpcode m).toNat = (mulOpToOpcode op).toNat) : m = op := by
  rcases m with ⟨a, b, c⟩; rcases op with ⟨a', b', c'⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    first
      | rfl
      | (exact absurd hm (by decide))
      | (exact absurd hop (by decide))
      | (exact absurd h (by decide))

/-- The guarded projection fixes the canonical multiply record for each opcode. -/
theorem instrToProgramRow_inv_mul' {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (op : mul_op) (hcanon : mulOpCanonical op = true)
    (h : instrToProgramRow' pc i = some row)
    (hop : row.opcode = ((mulOpToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx, i = .MUL (rs2, rs1, rd, op) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] := by
  obtain ⟨rs2, rs1, rd, m, rfl, opcode, fields⟩ := project_mul op (instrToProgramRow'_some h) hop himm
  obtain rfl := mulOp_canonical_inj m op (instrToProgramRow'_mul_canonical h) hcanon opcode
  exact ⟨rs2, rs1, rd, rfl, fields⟩

/-- Inverting MULHSU requires the signed first operand and unsigned second operand. -/
theorem instrToProgramRow_inv_mulhsu {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow' pc i = some row)
    (hop : row.opcode = ((Opcode.MULHSU).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx,
      i = .MUL (rs2, rs1, rd, ⟨.High, .Signed, .Unsigned⟩) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] :=
  instrToProgramRow_inv_mul' ⟨.High, .Signed, .Unsigned⟩ rfl h hop himm

/-- The plain-MUL corollary — the 4-preimage case, also unblocked. -/
theorem instrToProgramRow_inv_mul_low {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow' pc i = some row)
    (hop : row.opcode = ((Opcode.MUL).toNat : ZMod p))
    (himm : row.imm_c = (0 : ZMod p)) :
    ∃ rs2 rs1 rd : regidx,
      i = .MUL (rs2, rs1, rd, ⟨.Low, .Signed, .Signed⟩) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = #v[regidxVal rs2, 0, 0, 0] :=
  instrToProgramRow_inv_mul' ⟨.Low, .Signed, .Signed⟩ rfl h hop himm

/-- Recover a canonical multiply operation in every configured state. -/
theorem decodesMul {prog : GuestProgram} {row : ProgramRow (ZMod p)} (op : mul_op)
    (hcanon : mulOpCanonical op = true)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((mulOpToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_mul' op hcanon hrow hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- ∀-configured-state MULW decode producer (mirrors `decodesDivw`; no `mul_op`). -/
theorem decodesMulw {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row)
    (hop : row.opcode = ((Opcode.MULW).toNat : ZMod p)) (himm : row.imm_c = 0) :
    ∃ (w : BitVec 32) (rs2 rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.MULW (.Regidx rs2, .Regidx rs1, .Regidx rd)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0] := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨rs2r, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_mulw (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, rs2, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-! ## Conditional branches -/

/-- Recover the comparison registers and branch displacement. -/
theorem instrToProgramRow_inv_btype {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramChip.ProgramRow (ZMod p)}
    (op : bop) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((bopToOpcode op).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 13) (rs2 rs1 : regidx), i = .BTYPE (imm, rs2, rs1, op) ∧
      row.op_a = regidxVal rs1 ∧ row.op_b = #v[regidxVal rs2, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)
  · rename_i imm rs2 rs1 op'
    have hz : (bopToOpcode op').toNat = (bopToOpcode op).toNat := opcodeCast_inj hop
    obtain rfl : op' = op := by
      cases op' <;> cases op <;> first | rfl | (exact absurd hz (by decide))
    exact ⟨imm, rs2, rs1, rfl, rfl, rfl, rfl⟩
  · rename_i imm rs1 rd isU width
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> cases op <;> (simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width
    exact absurd (opcodeCast_inj hop)
      (by cases op <;> (simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop) (by cases op' <;> cases op <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop) (by cases op <;> decide)

/-- Recover the branch instruction in every configured state. -/
theorem decodesBType {prog : GuestProgram} {row : ProgramChip.ProgramRow (ZMod p)} (op : bop)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((bopToOpcode op).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 13) (rs2 rs1 : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)) sc) ∧
      row.op_a = (rs1.toNat : ZMod p) ∧
      row.op_b = #v[(rs2.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs2r, rs1r, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_btype op (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r
  exact ⟨w, imm, rs2, rs1, hfetch, hrun, ha, hb, hc⟩

end SP1Clean.Semantics
