/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Semantics.ISA.ProgramProjection

/-! # Recovering loads and stores from committed rows

The raw projection characterizes the registers, offset and opcode. On the
guarded image the opcode also fixes the access width and load extension.
The image restriction matters at width eight, where invalid widths may
share an opcode with valid instructions.
-/

@[expose] public section

open LeanRV64D
namespace SP1Clean.Semantics

open Sail LeanRV64D LeanRV64D.Functions
open SP1Clean.ProgramChip (ProgramRow)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-! ## Load operands -/

/-- Recover a load and its projected opcode before applying a width or signedness argument. -/
private theorem project_load {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (width : word_width) (isU : Bool)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((loadOpcode width isU).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs1 rd : regidx) (u : Bool) (w : word_width),
      i = .LOAD (imm, rs1, rd, u, w) ∧ (loadOpcode w u).toNat = (loadOpcode width isU).toNat ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [iopToOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [uopToOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop)
      (by simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop)
      (by simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [bopToOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs1 rd isU' width'
    exact ⟨imm, rs1, rd, isU', width', rfl, opcodeCast_inj hop, rfl, rfl, rfl⟩
  · rename_i imm rs2 rs1 width'
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [sopToOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [sopwToOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop)
      (by simp only [loadOpcode, Opcode.toNat]; split_ifs <;> decide)

/-- Recover the load at a width and sign identifiable from the raw opcode. -/
theorem instrToProgramRow_inv_load {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (width : word_width) (isU : Bool)
    (hpin : ∀ (w' : word_width) (u' : Bool),
      (loadOpcode w' u').toNat = (loadOpcode width isU).toNat → w' = width ∧ u' = isU)
    (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((loadOpcode width isU).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs1 rd : regidx), i = .LOAD (imm, rs1, rd, isU, width) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨imm, rs1, rd, u, w, rfl, opcode, fields⟩ := project_load width isU h hop himm
  obtain ⟨rfl, rfl⟩ := hpin w u opcode
  exact ⟨imm, rs1, rd, rfl, fields⟩

/-! ## Load opcode injectivity -/

theorem loadOpcode_one (isU : Bool) :
    loadOpcode (1 : word_width) isU = if isU then Opcode.LBU else Opcode.LB := by
  unfold loadOpcode; rw [ite_eq_left (beq_self_eq_true (1 : word_width))]

theorem loadOpcode_two (isU : Bool) :
    loadOpcode (2 : word_width) isU = if isU then Opcode.LHU else Opcode.LH := by
  unfold loadOpcode
  rw [ite_eq_right (by decide), ite_eq_left (beq_self_eq_true (2 : word_width))]

theorem loadOpcode_four (isU : Bool) :
    loadOpcode (4 : word_width) isU = if isU then Opcode.LWU else Opcode.LW := by
  unfold loadOpcode
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (beq_self_eq_true (4 : word_width))]

theorem loadOpcode_eight (isU : Bool) : loadOpcode (8 : word_width) isU = Opcode.LD := by
  unfold loadOpcode
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **`loadOpcode` is injective on the decoder image** {(1,*),(2,*),(4,*),(8,false)}. -/
theorem loadOpcode_inj_on_valid (w w' : word_width) (u u' : Bool)
    (hw : loadWidthOK w u = true) (hw' : loadWidthOK w' u' = true)
    (h : (loadOpcode w u).toNat = (loadOpcode w' u').toNat) : w = w' ∧ u = u' := by
  have hc : w = 1 ∨ w = 2 ∨ w = 4 ∨ (w = 8 ∧ u = false) := by
    simp only [loadWidthOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at hw
    tauto
  have hc' : w' = 1 ∨ w' = 2 ∨ w' = 4 ∨ (w' = 8 ∧ u' = false) := by
    simp only [loadWidthOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at hw'
    tauto
  rcases hc with rfl | rfl | rfl | ⟨rfl, rfl⟩ <;>
    rcases hc' with rfl | rfl | rfl | ⟨rfl, rfl⟩ <;>
    simp only [loadOpcode_one, loadOpcode_two, loadOpcode_four, loadOpcode_eight] at h <;>
    (try cases u) <;> (try cases u') <;>
    (try simp at h) <;>
    first
      | exact ⟨rfl, rfl⟩
      | exact absurd h (by decide)

/-- Recover a load in every configured state when its raw opcode determines both width and sign. -/
theorem decodesLoad {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (width : word_width) (isU : Bool)
    (hpin : ∀ (w' : word_width) (u' : Bool),
      (loadOpcode w' u').toNat = (loadOpcode width isU).toNat → w' = width ∧ u' = isU)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((loadOpcode width isU).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.LOAD (imm, .Regidx rs1, .Regidx rd, isU, width)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_load width isU hpin (instrToProgramRow'_some hrow) hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-- Recover the exact load operands from a guarded row, including the doubleword case. -/
theorem instrToProgramRow_inv_load' {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (width : word_width) (isU : Bool) (hwidth : loadWidthOK width isU = true)
    (h : instrToProgramRow' pc i = some row)
    (hop : row.opcode = ((loadOpcode width isU).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs1 rd : regidx), i = .LOAD (imm, rs1, rd, isU, width) ∧
      row.op_a = regidxVal rd ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨imm, rs1, rd, u, w, rfl, opcode, fields⟩ :=
    project_load width isU (instrToProgramRow'_some h) hop himm
  obtain ⟨rfl, rfl⟩ := loadOpcode_inj_on_valid w width u isU (instrToProgramRow'_load_valid h) hwidth opcode
  exact ⟨imm, rs1, rd, rfl, fields⟩

/-- Recover a load in every configured state using the valid width and sign recorded by the decoder. -/
theorem decodesLoad' {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (width : word_width) (isU : Bool)
    (hwidth : loadWidthOK width isU = true)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((loadOpcode width isU).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs1 rd : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.LOAD (imm, .Regidx rs1, .Regidx rd, isU, width)) sc) ∧
      row.op_a = (rd.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs1r, rdr, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_load' width isU hwidth hrow hop himm
  obtain ⟨rs1⟩ := rs1r; obtain ⟨rd⟩ := rdr
  exact ⟨w, imm, rs1, rd, hfetch, hrun, ha, hb, hc⟩

/-! ## Store operands -/

/-- `(storeOpcode 1).toNat = 36` (SB). Proven via `beq_self_eq_true` (NOT `rfl`/`decide`) so the
kernel never deep-reduces the `word_width = Int` comparison; the `SB.toNat = 36` tail is a small
enum `rfl`. Isolates the one Int-literal reduction the store adapter needs. -/
theorem storeOpcode_one_toNat : (storeOpcode (1 : word_width)).toNat = 36 := by
  have hsb : storeOpcode (1 : word_width) = Opcode.SB := by
    unfold storeOpcode; rw [ite_eq_left (beq_self_eq_true (1 : word_width))]
  rw [hsb]; rfl

/-- SB identifies its width even before restricting to the decoder image. -/
theorem storeOpcode_pin_one (w' : word_width)
    (h : (storeOpcode w').toNat = (storeOpcode (1 : word_width)).toNat) : w' = 1 := by
  rw [storeOpcode_one_toNat] at h; simp only [storeOpcode] at h
  split_ifs at h with h1 h2 h3
  · simpa using h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- `(storeOpcode 2).toNat = 37` (SH). Same `beq_self_eq_true` discipline as width 1 — no kernel
deep-reduction of the `word_width = Int` comparison. -/
theorem storeOpcode_two_toNat : (storeOpcode (2 : word_width)).toNat = 37 := by
  have hsh : storeOpcode (2 : word_width) = Opcode.SH := by
    unfold storeOpcode; rw [ite_eq_right (by decide), ite_eq_left (beq_self_eq_true (2 : word_width))]
  rw [hsh]; rfl

/-- `(storeOpcode 4).toNat = 38` (SW). -/
theorem storeOpcode_four_toNat : (storeOpcode (4 : word_width)).toNat = 38 := by
  have hsw : storeOpcode (4 : word_width) = Opcode.SW := by
    unfold storeOpcode; rw [ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (beq_self_eq_true (4 : word_width))]
  rw [hsw]; rfl

/-- SH identifies its width even before restricting to the decoder image. -/
theorem storeOpcode_pin_two (w' : word_width)
    (h : (storeOpcode w').toNat = (storeOpcode (2 : word_width)).toNat) : w' = 2 := by
  rw [storeOpcode_two_toNat] at h; simp only [storeOpcode] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (by decide)
  · simpa using h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- SW identifies its width even before restricting to the decoder image. -/
theorem storeOpcode_pin_four (w' : word_width)
    (h : (storeOpcode w').toNat = (storeOpcode (4 : word_width)).toNat) : w' = 4 := by
  rw [storeOpcode_four_toNat] at h; simp only [storeOpcode] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · simpa using h3
  · exact absurd h (by decide)

/-- Recover a store from its opcode, retaining the width equation for the caller. -/
theorem instrToProgramRow_inv_store {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramChip.ProgramRow (ZMod p)}
    (width : word_width) (h : instrToProgramRow pc i = some row)
    (hop : row.opcode = ((storeOpcode width).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs2 rs1 : regidx) (width' : word_width),
      i = .STORE (imm, rs2, rs1, width') ∧
      (storeOpcode width').toNat = (storeOpcode width).toNat ∧
      row.op_a = regidxVal rs2 ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  have honezero : (1 : ZMod p) ≠ 0 := by
    exact one_ne_zero
  simp only [instrToProgramRow] at h
  split at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst h)
  all_goals (try (exact absurd himm.symm honezero))
  · rename_i imm rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [storeOpcode, iopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [storeOpcode, uopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rd
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide)
  · rename_i imm rs2 rs1 op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [storeOpcode, bopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs1 rd isU width2
    exact absurd (opcodeCast_inj hop)
      (by cases isU <;> (simp only [storeOpcode, loadOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs2 rs1 width'
    exact ⟨imm, rs2, rs1, width', rfl, opcodeCast_inj hop, rfl, rfl, rfl⟩
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [storeOpcode, sopToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i shamt rs1 rd op'
    exact absurd (opcodeCast_inj hop)
      (by cases op' <;> (simp only [storeOpcode, sopwToOpcode, Opcode.toNat]; split_ifs <;> decide))
  · rename_i imm rs1 rd
    exact absurd (opcodeCast_inj hop)
      (by simp only [storeOpcode, Opcode.toNat]; split_ifs <;> decide)

/-! ## Store opcode injectivity -/

/-- `(storeOpcode 8).toNat = 39` (SD) — completing the existing 1/2/4 pin family. -/
theorem storeOpcode_eight_toNat : (storeOpcode (8 : word_width)).toNat = 39 := by
  have hsd : storeOpcode (8 : word_width) = Opcode.SD := by
    unfold storeOpcode
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [hsd]; rfl

/-- The store opcode determines the byte width on the decoder image. -/
theorem storeOpcode_inj_on_valid (w w' : word_width)
    (hw : storeWidthOK w = true) (hw' : storeWidthOK w' = true)
    (h : (storeOpcode w).toNat = (storeOpcode w').toNat) : w = w' := by
  have hc : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
    simp only [storeWidthOK, Bool.or_eq_true, beq_iff_eq] at hw; tauto
  have hc' : w' = 1 ∨ w' = 2 ∨ w' = 4 ∨ w' = 8 := by
    simp only [storeWidthOK, Bool.or_eq_true, beq_iff_eq] at hw'; tauto
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl | rfl <;>
    simp only [storeOpcode_one_toNat, storeOpcode_two_toNat, storeOpcode_four_toNat,
      storeOpcode_eight_toNat] at h <;>
    first
      | rfl
      | exact absurd h (by decide)

/-- The SD pin — impossible without the guard. -/
theorem storeOpcode_pin_eight (w' : word_width) (hw' : storeWidthOK w' = true)
    (h : (storeOpcode w').toNat = (storeOpcode (8 : word_width)).toNat) : w' = 8 :=
  storeOpcode_inj_on_valid w' 8 hw' (by decide) h

/-- Recover a store in every configured state if its raw opcode uniquely identifies the width. -/
theorem decodesStore {prog : GuestProgram} {row : ProgramChip.ProgramRow (ZMod p)}
    (width : word_width)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((storeOpcode width).toNat : ZMod p)) (himm : row.imm_c = 1)
    (hpin : ∀ w' : word_width, (storeOpcode w').toNat = (storeOpcode width).toNat → w' = width) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs2 rs1 : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.STORE (imm, .Regidx rs2, .Regidx rs1, width)) sc) ∧
      row.op_a = (rs2.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs2r, rs1r, width', rfl, hwop, ha, hb, hc⟩ :=
    instrToProgramRow_inv_store width (instrToProgramRow'_some hrow) hop himm
  obtain rfl : width' = width := hpin width' hwop
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r
  exact ⟨w, imm, rs2, rs1, hfetch, hrun, ha, hb, hc⟩

/-- Recover the exact store operands from a guarded row, including the doubleword case. -/
theorem instrToProgramRow_inv_store' {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (width : word_width) (hwidth : storeWidthOK width = true)
    (h : instrToProgramRow' pc i = some row)
    (hop : row.opcode = ((storeOpcode width).toNat : ZMod p))
    (himm : row.imm_c = (1 : ZMod p)) :
    ∃ (imm : BitVec 12) (rs2 rs1 : regidx), i = .STORE (imm, rs2, rs1, width) ∧
      row.op_a = regidxVal rs2 ∧ row.op_b = #v[regidxVal rs1, 0, 0, 0]
      ∧ row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨imm, rs2, rs1, w, rfl, opcode, fields⟩ :=
    instrToProgramRow_inv_store width (instrToProgramRow'_some h) hop himm
  obtain rfl := storeOpcode_inj_on_valid w width (instrToProgramRow'_store_valid h) hwidth opcode
  exact ⟨imm, rs2, rs1, rfl, fields⟩

/-- Recover a store in every configured state at any valid byte width. -/
theorem decodesStore' {prog : GuestProgram} {row : ProgramChip.ProgramRow (ZMod p)}
    (width : word_width)
    (hwidth : storeWidthOK width = true)
    (h : decodedInROM prog row)
    (hop : row.opcode = ((storeOpcode width).toNat : ZMod p)) (himm : row.imm_c = 1) :
    ∃ (w : BitVec 32) (imm : BitVec 12) (rs2 rs1 : BitVec 5),
      prog.fetchWord (pcBitsOfRow row) = some w ∧
      (∀ sc, SailConfigured sc → (runSail (ext_decode w)) sc
        = .ok (instruction.STORE (imm, .Regidx rs2, .Regidx rs1, width)) sc) ∧
      row.op_a = (rs2.toNat : ZMod p) ∧
      row.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] ∧
      row.op_c = Word.ofBitVec64 (imm.signExtend 64) := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  obtain ⟨imm, rs2r, rs1r, rfl, ha, hb, hc⟩ :=
    instrToProgramRow_inv_store' width hwidth hrow hop himm
  obtain ⟨rs2⟩ := rs2r; obtain ⟨rs1⟩ := rs1r
  exact ⟨w, imm, rs2, rs1, hfetch, hrun, ha, hb, hc⟩

end SP1Clean.Semantics
