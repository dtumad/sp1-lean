module

import SP1Clean.Semantics.Sail.SailMemoryExecute
import SP1Clean.Semantics.Sail.SailControlExecute
public import SP1Clean.Semantics.Sail.SailArithmeticExecute
import SP1Clean.Semantics.Sail.SailExecuteDispatch
public import SP1Clean.Proofs.Sail.Retire
import SP1Clean.Semantics.ISA.Decode

/-! # From decoded instructions to Sail steps

Each proof connects a decoded row to an execute-stage result and applies the
retirement lemmas. The register destination determines whether to commit the
result or discard it. Both cases establish the same full row transition.
-/

public section

open LeanRV64D
namespace SP1Clean.Advance

open SP1Clean Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions
open SP1Clean.Soundness SP1Clean.Semantics SP1Clean.Trace
open SP1Clean.TryStepReduction
open SP1Clean.SailMem

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-! ## Register destinations -/

/-- The adapter either commits the computed value to a nonzero register or
discards the result. The latter case makes no claim about a write value. -/
private inductive Writeback (r : Trace.RowView (ZMod p)) (value : BitVec 64) : Prop where
  | commit (live : r.adapter.op_a ≠ 0) (writes : r.commit.writesReg = true)
      (result : Word.toBitVec64 r.rdWrite = value)
  | discard (zero : r.adapter.op_a = 0) (silent : r.commit.writesReg = false)

/-- The decoded destination controls both Sail's write and the adapter's write flag.
Fetch the instruction once, carry the register frame through the step, and select
the correct retirement proof after interpreting the destination. -/
private theorem advance_value {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (rd : BitVec 5) {w : BitVec 32} {I : instruction} {value : BitVec 64}
    (cfg : SailConfigured s) (rom : RomLoaded prog s)
    (pc : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (fetch : prog.fetchWord (rcvPcOf (stateAccess r)) = some w)
    (decode : ∀ sc, SailConfigured sc → runSail (ext_decode w) sc = .ok I sc)
    (dst : r.adapter.op_a = (rd.toNat : ZMod p))
    (step : ∀ t : SailState, (∀ idx : BitVec 5, t.get_reg? idx = s.get_reg? idx) →
      t.regs.get? Register.PC = some (rcvPcOf (stateAccess r)) → t.mem = s.mem → SailConfigured t →
      runSail (execute I) t = .ok (ExecutionResult.Retire_Success ())
        (if rd = 0#5 then t else
          {t with regs := t.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}))
    (result : Writeback r value)
    (straight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (low : (r.state.pc[0]).val < 2 ^ 16) (noMem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  have ready := fetchReady_of_romLoaded prog s _ w rom fetch pc
  have decoded : ∀ t : SailState, SailConfigured t →
      runSail (ext_decode (w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++
        w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) t = .ok I t := by
    rw [word_reassemble]
    exact decode
  cases result with
  | commit live writes eq =>
    have nonzero : rd ≠ 0#5 := by
      intro h
      apply live
      simp [dst, h]
    refine advance_load_core I rd value _ _ _ _ _ cfg pc rfl ready decoded ?_
      nonzero dst.symm eq straight low writes noMem
    intro t regs pc' mem _ config
    have executed := step t regs (pc'.trans pc) mem config
    rwa [ite_eq_right nonzero] at executed
  | discard zero silent =>
    have isZero : rd = 0#5 := by
      apply regidx_bv_inj (p := p)
      rw [← dst, zero]
      simp
    refine advance_load_x0_core I _ _ _ _ _ cfg pc rfl ready decoded ?_ straight low silent noMem
    intro t regs pc' mem _ config
    have executed := step t regs (pc'.trans pc) mem config
    rwa [ite_eq_left isZero] at executed

omit [Fact (2 ^ 17 < p)] in
/-- Reading an operand through its committed four-limb register index. -/
private theorem read_register {s : SailState} {x : BitVec 5} {v : BitVec 64}
    {a : Word (ZMod p)} {flag : ZMod p}
    (bound : ∀ i : BitVec 5, flag = 0 → (i.toNat : ZMod p) = a[0] → s.get_reg? i = some v)
    (register : flag = 0) (index : a = #v[(x.toNat : ZMod p), 0, 0, 0]) :
    s.get_reg? x = some v := by
  apply bound x register
  rw [index]
  rfl

/-- The two source words of a register operation come from the memory ledger
and remain available when the configured machine enters the execute stage. -/
private theorem advance_registers {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (rs2 rs1 rd : BitVec 5) {w : BitVec 32} {I : instruction} {value : BitVec 64}
    (cfg : SailConfigured s) (rom : RomLoaded prog s)
    (pc : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (fetch : prog.fetchWord (rcvPcOf (stateAccess r)) = some w)
    (decode : ∀ sc, SailConfigured sc → runSail (ext_decode w) sc = .ok I sc)
    (dst : r.adapter.op_a = (rd.toNat : ZMod p))
    (bound : ValueOperandsBound r s) (b : r.adapter.imm_b = 0) (c : r.adapter.imm_c = 0)
    (left : r.adapter.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0])
    (right : r.adapter.op_c = #v[(rs2.toNat : ZMod p), 0, 0, 0])
    (step : ∀ t : SailState,
      t.get_reg? rs1 = some (Word.toBitVec64 r.adapter.op_b_memory.prev_value) →
      t.get_reg? rs2 = some (Word.toBitVec64 r.adapter.op_c_memory.prev_value) →
      runSail (execute I) t = .ok (ExecutionResult.Retire_Success ())
        (if rd = 0#5 then t else
          {t with regs := t.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}))
    (result : Writeback r value)
    (straight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (low : (r.state.pc[0]).val < 2 ^ 16) (noMem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_value rd cfg rom pc fetch decode dst ?_ result straight low noMem
  intro t frame _ _ _
  exact step t ((frame rs1).trans (read_register bound.1 b left))
    ((frame rs2).trans (read_register bound.2 c right))

/-- **The R-type chip `advance` — RowView-generic, one call per chip.** For any straight-line R-type row
`r` refined by `s` (config + ROM + the committed pc), the Memory-bus value bound (`ValueOperandsBound`),
the Program-bus fetch truth (`decodedInROM`), the opcode/imm column shape, the routing fact `op_a ≠ 0`,
the low-pc-limb bound, and the `Spec`-derived write value `hval`, one real `try_step` produces the row's
committed `RowEffect`. Absorbs the whole per-chip plumbing — the ∀-state decode (`decodesRType`), the fetch
(`fetchReady_of_romLoaded`), and the two register reads — over `advance_write_core`, so each chip's adapter
only unpacks its own `Spec` for `hval`/`hpc0` and supplies the column-shape facts by `rfl`. **The only
per-chip-varying inputs are `op` and `hval`.** -/
theorem advance_of_rtype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : rop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((ropToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = execute_RTYPE_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_c_memory.prev_value) op)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ :=
    decodesRType op hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (rtype_execute_reaches rs2 rs1 rd op _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- **The W-op chip `advance` — RowView-generic, one call per chip and 32-bit W-op** (`AddwChip`/`SubwChip`,
and the `*W` variants of Shift). The `execute_RTYPEW` twin of `advance_of_rtype`: identical straight-line,
two-read composition, only the decode (`decodesRTypew`) / execute (`rtypew_execute_reaches`) / write value
(`execute_RTYPEW_pure`) are the W forms. The only per-chip inputs are `op` and the `Spec`-derived `hval`
(`rdWrite = execute_RTYPEW_pure op_b op_c op` — the low-32 op sign-extended). -/
theorem advance_of_rtypew {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : ropw)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((ropwToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = execute_RTYPEW_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_c_memory.prev_value) op)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ :=
    decodesRTypew op hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (rtypew_execute_reaches rs2 rs1 rd op _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- **The I-type chip `advance` — RowView-generic, one call per chip and immediate ALU op** (`AddiChip`,
and the immediate forms of Bitwise/Lt). The I-type twin of `advance_of_rtype`: straight-line, one register
read (`rs1` → `op_b`), and the `op_c` column is the sign-extended immediate (`imm_c = 1`), whose 64-bit
value the round-trip `Word.toBitVec64_ofBitVec64` recovers. Feeds the shared `advance_write_core` with
`itype_execute_reaches op`; the only per-chip inputs are `op` and the `Spec`-derived write identity `hval`
(`rdWrite = execute_ITYPE_pure op_b op_c op`). -/
theorem advance_of_itype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : iop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((iopToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = execute_ITYPE_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_c) op)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesIType op hdecrom hop himmc
  have himmbind : Word.toBitVec64 r.adapter.op_c = imm.signExtend 64 := by
    rw [show r.adapter.op_c = Word.ofBitVec64 (imm.signExtend 64) from hopc]
    exact Word.toBitVec64_ofBitVec64 _
  have hval' : Word.toBitVec64 r.rdWrite
      = execute_ITYPE_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value) (imm.signExtend 64) op := by
    rw [hval, himmbind]
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => itype_execute_reaches imm rs1 rd op
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.commit hnonX0 hwrites hval') hstraight hpc0 hnomem

/-- The 64-bit shift-immediate `advance`.  Unlike ordinary I-type ALU instructions, Sail represents
these with `.SHIFTIOP` and a six-bit immediate.  The committed Program operand is still a 64-bit word;
decode and the `Word.ofBitVec64` round trip recover its low six bits exactly. -/
theorem advance_of_shiftitype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (op : sop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((sopToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = execute_SHIFTIOP_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
          ((Word.toBitVec64 r.adapter.op_c).setWidth 6) op)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, shamt, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ :=
    decodesShiftIType op hdecrom hop himmc
  have himmbind : (Word.toBitVec64 r.adapter.op_c).setWidth 6 = shamt := by
    rw [show r.adapter.op_c = Word.ofBitVec64 (shamt.setWidth 64) from hopc,
      Word.toBitVec64_ofBitVec64]
    simp
  have hval' : Word.toBitVec64 r.rdWrite
      = execute_SHIFTIOP_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value) shamt op := by
    rw [hval, himmbind]
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => shiftitype_execute_reaches shamt rs1 rd op
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.commit hnonX0 hwrites hval') hstraight hpc0 hnomem

/-- The word shift-immediate `advance`, using Sail's distinct `.SHIFTIWOP` instruction and five-bit
shift amount. -/
theorem advance_of_shiftiwtype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (op : sopw)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((sopwToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = execute_SHIFTIWOP_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
          ((Word.toBitVec64 r.adapter.op_c).setWidth 5) op)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, shamt, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ :=
    decodesShiftIWType op hdecrom hop himmc
  have himmbind : (Word.toBitVec64 r.adapter.op_c).setWidth 5 = shamt := by
    rw [show r.adapter.op_c = Word.ofBitVec64 (shamt.setWidth 64) from hopc,
      Word.toBitVec64_ofBitVec64]
    simp
  have hval' : Word.toBitVec64 r.rdWrite
      = execute_SHIFTIWOP_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value) shamt op := by
    rw [hval, himmbind]
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => shiftiwtype_execute_reaches shamt rs1 rd op
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.commit hnonX0 hwrites hval') hstraight hpc0 hnomem

/-- **The ADDIW chip `advance` — RowView-generic** (the immediate branch of `AddwChip`). The `.ADDIW` twin of
`advance_of_itype`: straight-line, one register read (`rs1` → `op_b`), the `op_c` column the sign-extended
immediate (`imm_c = 1`); feeds `advance_write_core` with `execute_ADDIW_reaches`. The per-chip inputs are the
fixed opcode `ADDW` (= 19, ADDIW shares it) and the `Spec`-derived write identity `hval`
(`rdWrite = execute_ADDIW_pure op_b op_c`). -/
theorem advance_of_addiw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.ADDW).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = execute_ADDIW_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_c))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesADDIW hdecrom hop himmc
  have himmbind : Word.toBitVec64 r.adapter.op_c = imm.signExtend 64 := by
    rw [show r.adapter.op_c = Word.ofBitVec64 (imm.signExtend 64) from hopc]
    exact Word.toBitVec64_ofBitVec64 _
  have hval' : Word.toBitVec64 r.rdWrite
      = execute_ADDIW_pure (Word.toBitVec64 r.adapter.op_b_memory.prev_value) (imm.signExtend 64) := by
    rw [hval, himmbind]
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => execute_ADDIW_reaches imm rs1 rd
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.commit hnonX0 hwrites hval') hstraight hpc0 hnomem

/-- **The U-type chip `advance` — RowView-generic** (`UTypeChip`, LUI/AUIPC). No register reads (`imm_b =
imm_c = 1`); the write value is the immediate (LUI) or pc-relative (AUIPC), the latter reading the pc through
the shared core's **pc-frame** `hexec`. The chip supplies `hval` as a function of *the immediate its `op_b`
column encodes* — the decode (`decodesUType`) hands back that immediate (`op_b = Word.ofBitVec64
((imm.signExtend 64) <<< 12)`), and the chip's `immOf`/`RV64.lui`/`RV64.auipc` facts discharge it. -/
theorem advance_of_utype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : uop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((uopToOpcode op).toNat : ZMod p))
    (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : ∀ imm : BitVec 20, r.adapter.op_b = Word.ofBitVec64 ((imm.signExtend 64) <<< 12) →
      Word.toBitVec64 r.rdWrite = execute_UTYPE_pure op (rcvPcOf (stateAccess r)) imm)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rd, hfetch, hdecw, hopa, hopb⟩ := decodesUType op hdecrom hop himmc
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t _ pc _ _ => execute_UTYPE_reaches imm rd op _ t pc)
    (.commit hnonX0 hwrites (hval imm hopb)) hstraight hpc0 hnomem

/-! ## Multiplication, division and remainder -/

/-- The canonical multiply operation determines which half of the product reaches the destination. -/
theorem advance_of_mul {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (op : mul_op) (hcanon : mulOpCanonical op = true)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((mulOpToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0) (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = SailRV64.mul (Word.toBitVec64 r.adapter.op_c_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_b_memory.prev_value) op)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesMul op hcanon hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_MUL_reaches rs2 rs1 rd op _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- The **register-writing** MULW chip `advance` (RowView-generic; mirrors `advance_of_divw`).  No
`mul_op` — MULW is fixed by its own opcode; writes `rd` the 32→64 sign-extended low product. -/
theorem advance_of_mulw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.MULW).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0) (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = SailRV64.mulw (Word.toBitVec64 r.adapter.op_c_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_b_memory.prev_value))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesMulw hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_MULW_reaches rs2 rs1 rd _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- The DIV/DIVU chip `advance` (RowView-generic; mirrors `advance_of_rtype`). -/
theorem advance_of_div {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.DIVU else Opcode.DIV)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0) (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = SailRV64.div (Word.toBitVec64 r.adapter.op_c_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_b_memory.prev_value) isU)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesDiv isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_DIV_reaches rs2 rs1 rd isU _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- The REM/REMU chip `advance` (RowView-generic; note the bool-first `SailRV64.rem isU op_c op_b`). -/
theorem advance_of_rem {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.REMU else Opcode.REM)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0) (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = SailRV64.rem isU (Word.toBitVec64 r.adapter.op_c_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_b_memory.prev_value))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesRem isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_REM_reaches rs2 rs1 rd isU _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- The DIVW/DIVUW chip `advance` (RowView-generic). -/
theorem advance_of_divw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.DIVUW else Opcode.DIVW)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0) (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = SailRV64.divw (Word.toBitVec64 r.adapter.op_c_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_b_memory.prev_value) isU)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesDivw isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_DIVW_reaches rs2 rs1 rd isU _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- The REMW/REMUW chip `advance` (RowView-generic; bool-first `SailRV64.remw isU op_c op_b`). -/
theorem advance_of_remw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.REMUW else Opcode.REMW)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0) (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hval : Word.toBitVec64 r.rdWrite
      = SailRV64.remw isU (Word.toBitVec64 r.adapter.op_c_memory.prev_value)
          (Word.toBitVec64 r.adapter.op_b_memory.prev_value))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesRemw isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_REMW_reaches rs2 rs1 rd isU _ _)
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem

/-- **U-type into x0.** The decoded destination is forced to `x0` by `op_a = 0`; Sail therefore
discards the LUI/AUIPC result.  The row is a straight-line architectural no-write even though the
physical register-access adapter still emits its zero-valued `op_a` read-back at the `+4` slot. -/
theorem advance_of_utype_x0 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (op : uop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((uopToOpcode op).toNat : ZMod p))
    (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rd, hfetch, hdecw, hopa, _hopb⟩ := decodesUType op hdecrom hop himmc
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t _ pc _ _ => execute_UTYPE_reaches imm rd op _ t pc)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **R-type into x0** (ADD/SUB/XOR/OR/AND/SLL/SRL/SRA/SLT/SLTU, `imm_c = 0`).  Generic over `op`.
`rd` is forced to `0#5` from the committed `op_a = 0` (via `regidx_bv_inj`, the LoadX0 move), so the
`rtype_execute_reaches` value drops out (`ite_eq_left rfl`) and the whole row is straight-line no-write. -/
theorem advance_of_alu_x0_rtype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : rop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((ropToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesRType op hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (rtype_execute_reaches rs2 rs1 rd op _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **RTYPEW into x0** (ADDW/SUBW/SLLW/SRLW/SRAW, `imm_c = 0`).  The `execute_RTYPEW` twin of
`advance_of_alu_x0_rtype`. -/
theorem advance_of_alu_x0_rtypew {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : ropw)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((ropwToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesRTypew op hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (rtypew_execute_reaches rs2 rs1 rd op _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **ITYPE into x0** (ADDI, `imm_c = 1`).  One register read (`rs1` → `op_b`), the immediate in `op_c`. -/
theorem advance_of_alu_x0_itype {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (op : iop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((iopToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, hfetch, hdecw, hopa, hopb, _hopc⟩ := decodesIType op hdecrom hop himmc
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => itype_execute_reaches imm rs1 rd op
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **Shift-immediate into x0** (`SLLI`/`SRLI`/`SRAI`, `imm_c = 1`).  SP1 uses the same
internal opcode as the corresponding register shift and distinguishes the form through `imm_c`;
the discarded destination makes the row an architectural no-write. -/
theorem advance_of_alu_x0_shiftitype {prog : GuestProgram}
    {r : Trace.RowView (ZMod p)} {s : SailState} (op : sop)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((sopToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, shamt, rs1, rd, hfetch, hdecw, hopa, hopb, _hopc⟩ :=
    decodesShiftIType op hdecrom hop himmc
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => shiftitype_execute_reaches shamt rs1 rd op
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **Word shift-immediate into x0** (`SLLIW`/`SRLIW`/`SRAIW`, `imm_c = 1`). -/
theorem advance_of_alu_x0_shiftiwtype {prog : GuestProgram}
    {r : Trace.RowView (ZMod p)} {s : SailState} (op : sopw)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((sopwToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, shamt, rs1, rd, hfetch, hdecw, hopa, hopb, _hopc⟩ :=
    decodesShiftIWType op hdecrom hop himmc
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => shiftiwtype_execute_reaches shamt rs1 rd op
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **ADDIW into x0** (`opcode = ADDW`, `imm_c = 1`). -/
theorem advance_of_alu_x0_addiw {prog : GuestProgram}
    {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (Opcode.ADDW.toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, hfetch, hdecw, hopa, hopb, _hopc⟩ :=
    decodesADDIW hdecrom hop himmc
  exact advance_value rd hcfg hrom hpcread hfetch hdecw hopa
    (fun t frame _ _ _ => execute_ADDIW_reaches imm rs1 rd
      (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t
      ((frame rs1).trans (read_register hvalb.1 himmb hopb)))
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **DIV/DIVU into x0** (`imm_c = 0`). -/
theorem advance_of_alu_x0_div {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.DIVU else Opcode.DIV)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesDiv isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_DIV_reaches rs2 rs1 rd isU _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **REM/REMU into x0** (`imm_c = 0`; note the bool-first `SailRV64.rem isU`). -/
theorem advance_of_alu_x0_rem {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.REMU else Opcode.REM)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesRem isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_REM_reaches rs2 rs1 rd isU _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **DIVW/DIVUW into x0** (`imm_c = 0`). -/
theorem advance_of_alu_x0_divw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.DIVUW else Opcode.DIVW)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesDivw isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_DIVW_reaches rs2 rs1 rd isU _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **REMW/REMUW into x0** (`imm_c = 0`; bool-first `SailRV64.remw isU`). -/
theorem advance_of_alu_x0_remw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState} (isU : Bool)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = (((if isU then Opcode.REMUW else Opcode.REMW)).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesRemw isU hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_REMW_reaches rs2 rs1 rd isU _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- A canonical multiply targeting x0 discards its product. -/
theorem advance_of_alu_x0_mul {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (op : mul_op) (hcanon : mulOpCanonical op = true)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((mulOpToOpcode op).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesMul op hcanon hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_MUL_reaches rs2 rs1 rd op _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **MULW into x0** (`imm_c = 0`).  No `mul_op`, so the instruction is fully fixed by the
opcode — the `execute_MULW` twin of `advance_of_alu_x0_divw`. -/
theorem advance_of_alu_x0_mulw {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s) (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.MULW).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl) (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, rs2, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesMulw hdecrom hop himmc
  exact advance_registers rs2 rs1 rd hcfg hrom hpcread hfetch hdecw hopa
    hvalb himmb himmc hopb hopc (execute_MULW_reaches rs2 rs1 rd _ _)
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem

/-- **Complete AluX0 dispatch.**  The Byte-table range fact identifies SP1's dynamic
opcode as an ALU opcode, while the verification-key-bound Program row identifies the actual Sail
instruction constructor.  Dispatching on that constructor covers both register and immediate
forms without a second, manually synchronized `(opcode, imm_c)` enumeration. -/
theorem advance_of_alu_x0_program {prog : GuestProgram}
    {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hopcode : r.opcode.val < 29)
    (himmb : r.adapter.imm_b = 0)
    (hopa0 : r.adapter.op_a = 0) (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  have hdecrom' := hdecrom
  obtain ⟨_word, instruction, _fetch, _decoded, projected⟩ := hdecrom
  have projected' := instrToProgramRow'_some projected
  have isAlu := instrToProgramRow_isCoreAlu_of_opcode_lt projected' (by
    simpa only [programAccess, ProgramAccess.toRow] using hopcode)
  cases instruction <;> rename_i chunk <;> cases chunk <;> simp only [IsCoreAluInstruction] at isAlu
  case ITYPE args =>
    rcases args with ⟨imm, rs1, rd, op⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = ((iopToOpcode op).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have immediate : r.adapter.imm_c = 1 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_itype op hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb immediate hopa0 hpc0 hstraight hnowrite hnomem
  case SHIFTIOP args =>
    rcases args with ⟨shamt, rs1, rd, op⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = ((sopToOpcode op).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have immediate : r.adapter.imm_c = 1 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_shiftitype op hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb immediate hopa0 hpc0 hstraight hnowrite hnomem
  case RTYPE args =>
    rcases args with ⟨rs2, rs1, rd, op⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = ((ropToOpcode op).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_rtype op hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case ADDIW args =>
    rcases args with ⟨imm, rs1, rd⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = (Opcode.ADDW.toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have immediate : r.adapter.imm_c = 1 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_addiw hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb immediate hopa0 hpc0 hstraight hnowrite hnomem
  case RTYPEW args =>
    rcases args with ⟨rs2, rs1, rd, op⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = ((ropwToOpcode op).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_rtypew op hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case SHIFTIWOP args =>
    rcases args with ⟨shamt, rs1, rd, op⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = ((sopwToOpcode op).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have immediate : r.adapter.imm_c = 1 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_shiftiwtype op hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb immediate hopa0 hpc0 hstraight hnowrite hnomem
  case MUL args =>
    rcases args with ⟨rs2, rs1, rd, op⟩
    have canonical := instrToProgramRow'_mul_canonical projected
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = ((mulOpToOpcode op).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_mul op canonical hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case DIV args =>
    rcases args with ⟨rs2, rs1, rd, isU⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq :
        r.opcode = ((if isU then Opcode.DIVU else Opcode.DIV).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_div isU hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case REM args =>
    rcases args with ⟨rs2, rs1, rd, isU⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq :
        r.opcode = ((if isU then Opcode.REMU else Opcode.REM).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_rem isU hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case MULW args =>
    rcases args with ⟨rs2, rs1, rd⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq : r.opcode = (Opcode.MULW.toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_mulw hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case DIVW args =>
    rcases args with ⟨rs2, rs1, rd, isU⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq :
        r.opcode = ((if isU then Opcode.DIVUW else Opcode.DIVW).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_divw isU hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem
  case REMW args =>
    rcases args with ⟨rs2, rs1, rd, isU⟩
    simp only [instrToProgramRow, Option.some.injEq] at projected'
    have opcodeEq :
        r.opcode = ((if isU then Opcode.REMUW else Opcode.REMW).toNat : ZMod p) := by
      have fields := congrArg (fun row => row.opcode) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    have register : r.adapter.imm_c = 0 := by
      have fields := congrArg (fun row => row.imm_c) projected'
      simpa only [programAccess, ProgramAccess.toRow] using fields.symm
    exact advance_of_alu_x0_remw isU hcfg hrom hpcread hvalb hdecrom'
      opcodeEq himmb register hopa0 hpc0 hstraight hnowrite hnomem

/-- **The JAL chip `advance` — RowView-generic.** Over `advance_jump_core`: `rd := pc+4` (the link, via the
pc-frame) and `nextPC := pc + signExtend imm` (the target, the row's committed `next_pc`). The per-chip inputs
are the target relation `hsnd` (the committed send-pc = pc + the decoded offset), the link `hlink`
(`rdWrite = pc+4`), and the 4-alignment `halign` — all from the chip `Spec`. -/
theorem advance_of_jal {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.JAL).toNat : ZMod p))
    (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (halign : (sndPcOf (stateAccess r)).toNat % 4 = 0)
    (hsnd : ∀ imm : BitVec 21, r.adapter.op_b = Word.ofBitVec64 (imm.signExtend 64) →
       sndPcOf (stateAccess r) = rcvPcOf (stateAccess r) + sign_extend (m := 64) imm)
    (hlink : Word.toBitVec64 r.rdWrite = rcvPcOf (stateAccess r) + 4#64)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rd, hfetch, hdecw, hopa, hopb, _⟩ := decodesJal hdecrom hop himmc
  have hfetch' : prog.fetchWord (rcvPcOf (stateAccess r)) = some w := hfetch
  have hfetchReady := fetchReady_of_romLoaded prog s (rcvPcOf (stateAccess r)) w hrom hfetch' hpcread
  have hopa' : r.adapter.op_a = (rd.toNat : ZMod p) := hopa
  have hrd_ne : rd ≠ 0#5 := by intro h0; apply hnonX0; rw [hopa', h0]; simp
  have htgt : sndPcOf (stateAccess r) = rcvPcOf (stateAccess r) + sign_extend (m := 64) imm := hsnd imm hopb
  have halign' : (rcvPcOf (stateAccess r) + sign_extend (m := 64) imm) % 4#64 = 0 := by
    rw [← htgt]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using halign
  exact advance_jump_core (instruction.JAL (imm, .Regidx rd)) rd
    (rcvPcOf (stateAccess r) + sign_extend (m := 64) imm) (rcvPcOf (stateAccess r) + 4#64)
    (rcvPcOf (stateAccess r))
    (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)
    hcfg hpcread hfetchReady
    (fun sc hsc => by rw [word_reassemble w]; exact hdecw sc hsc)
    (fun t _hframe hpcf hnpc hinit _hcfg => by
      have reached := execute_JAL_reaches imm rd (rcvPcOf (stateAccess r)) t hinit
        (hpcf.trans hpcread) hnpc halign'
      rwa [ite_eq_right hrd_ne] at reached)
    hrd_ne hopa'.symm hlink htgt hwrites hnomem

/-- **The JALR chip `advance` — RowView-generic.** Over `advance_jump_core` (the config-threaded jump core),
reading `rs1` (→ `op_b`) via `ValueOperandsBound`: the target is the LSB-cleared `(rs1_val + signExtend imm)`
(the row's committed `next_pc`), the link `pc+4` written to `rd`. The per-chip inputs are `hsnd` (the LSB-clear
target relation), `hlink` (`rdWrite = pc+4`), and `halign`. -/
theorem advance_of_jalr {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.JALR).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (halign : (sndPcOf (stateAccess r)).toNat % 4 = 0)
    (hsnd : ∀ imm : BitVec 12, r.adapter.op_c = Word.ofBitVec64 (imm.signExtend 64) →
       sndPcOf (stateAccess r)
         = BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
             + sign_extend (m := 64) imm) 0 0#1)
    (hlink : Word.toBitVec64 r.rdWrite = rcvPcOf (stateAccess r) + 4#64)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesJalr hdecrom hop himmc
  have hfetch' : prog.fetchWord (rcvPcOf (stateAccess r)) = some w := hfetch
  have hfetchReady := fetchReady_of_romLoaded prog s (rcvPcOf (stateAccess r)) w hrom hfetch' hpcread
  have hidxb : (rs1.toNat : ZMod p) = r.adapter.op_b[0] := by
    have h : r.adapter.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] := hopb; rw [h]; rfl
  have hrs1 := hvalb.1 rs1 himmb hidxb
  have hopa' : r.adapter.op_a = (rd.toNat : ZMod p) := hopa
  have hrd_ne : rd ≠ 0#5 := by intro h0; apply hnonX0; rw [hopa', h0]; simp
  have htgt : sndPcOf (stateAccess r)
      = BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
          + sign_extend (m := 64) imm) 0 0#1 := hsnd imm hopc
  have halign' : (BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
      + sign_extend (m := 64) imm) 0 0#1) % 4#64 = 0 := by
    rw [← htgt]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_umod]; simpa using halign
  exact advance_jump_core (instruction.JALR (imm, .Regidx rs1, .Regidx rd)) rd
    (BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value + sign_extend (m := 64) imm) 0 0#1)
    (rcvPcOf (stateAccess r) + 4#64) (rcvPcOf (stateAccess r))
    (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)
    hcfg hpcread hfetchReady
    (fun sc hsc => by rw [word_reassemble w]; exact hdecw sc hsc)
    (fun t hframe _hpcf hnpc hinit hcfgt => by
      have reached := execute_JALR_reaches imm rs1 rd (rcvPcOf (stateAccess r))
        (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t hinit
        hcfgt.toValidMemConfig hnpc ((hframe rs1).trans hrs1) halign'
      rwa [ite_eq_right hrd_ne] at reached)
    hrd_ne hopa'.symm hlink htgt hwrites hnomem

/-! ### Jump-to-x0 adapters

JAL and JALR share their Rust tables between ordinary destination writes and `rd = x0`.
The latter still computes and commits the target PC, but Sail discards the link write.  These two
adapters reuse the branch ladder's computed-PC/no-register-write core rather than duplicating it. -/

/-- **JAL into x0.** The decoded destination is forced to `x0` by `op_a = 0`; only the computed
`nextPC` is architecturally committed. -/
theorem advance_of_jal_x0 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.JAL).toNat : ZMod p))
    (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (halign : (sndPcOf (stateAccess r)).toNat % 4 = 0)
    (hsnd : ∀ imm : BitVec 21, r.adapter.op_b = Word.ofBitVec64 (imm.signExtend 64) →
      sndPcOf (stateAccess r) = rcvPcOf (stateAccess r) + sign_extend (m := 64) imm)
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rd, hfetch, hdecw, hopa, hopb, _hopc⟩ := decodesJal hdecrom hop himmc
  have hfetch' : prog.fetchWord (rcvPcOf (stateAccess r)) = some w := hfetch
  have hfetchReady := fetchReady_of_romLoaded prog s (rcvPcOf (stateAccess r)) w hrom hfetch' hpcread
  have hopa' : r.adapter.op_a = (rd.toNat : ZMod p) := hopa
  have hrd0 : rd = 0#5 := by
    have hh : (rd.toNat : ZMod p) = ((0#5 : BitVec 5).toNat : ZMod p) := by
      rw [← hopa', hopa0]
      simp
    exact regidx_bv_inj hh
  subst hrd0
  have htgt : sndPcOf (stateAccess r) =
      rcvPcOf (stateAccess r) + sign_extend (m := 64) imm := hsnd imm hopb
  have halign' : (rcvPcOf (stateAccess r) + sign_extend (m := 64) imm) % 4#64 = 0 := by
    rw [← htgt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod]
    simpa using halign
  exact advance_of_ctrl (instruction.JAL (imm, .Regidx 0#5))
    (rcvPcOf (stateAccess r) + sign_extend (m := 64) imm) (rcvPcOf (stateAccess r))
    (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)
    hcfg hpcread hfetchReady
    (fun sc hsc => by rw [word_reassemble w]; exact hdecw sc hsc)
    (fun t _hframe hpcf hnpc hinit _hcfg => by
      have reached := execute_JAL_reaches imm 0#5 (rcvPcOf (stateAccess r)) t hinit
        (hpcf.trans hpcread) hnpc halign'
      rwa [ite_eq_left rfl] at reached)
    htgt hnowrite hnomem

/-- **JALR into x0.** The source register still comes from the grounded `op_b` pull; the link is
discarded and only the LSB-cleared target PC is committed. -/
theorem advance_of_jalr_x0 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((Opcode.JALR).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (halign : (sndPcOf (stateAccess r)).toNat % 4 = 0)
    (hsnd : ∀ imm : BitVec 12, r.adapter.op_c = Word.ofBitVec64 (imm.signExtend 64) →
      sndPcOf (stateAccess r) =
        BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
          + sign_extend (m := 64) imm) 0 0#1)
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, hfetch, hdecw, hopa, hopb, hopc⟩ := decodesJalr hdecrom hop himmc
  have hfetch' : prog.fetchWord (rcvPcOf (stateAccess r)) = some w := hfetch
  have hfetchReady := fetchReady_of_romLoaded prog s (rcvPcOf (stateAccess r)) w hrom hfetch' hpcread
  have hidxb : (rs1.toNat : ZMod p) = r.adapter.op_b[0] := by
    have h : r.adapter.op_b = #v[(rs1.toNat : ZMod p), 0, 0, 0] := hopb
    rw [h]
    rfl
  have hrs1 := hvalb.1 rs1 himmb hidxb
  have hopa' : r.adapter.op_a = (rd.toNat : ZMod p) := hopa
  have hrd0 : rd = 0#5 := by
    have hh : (rd.toNat : ZMod p) = ((0#5 : BitVec 5).toNat : ZMod p) := by
      rw [← hopa', hopa0]
      simp
    exact regidx_bv_inj hh
  subst hrd0
  have htgt : sndPcOf (stateAccess r) =
      BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + sign_extend (m := 64) imm) 0 0#1 := hsnd imm hopc
  have halign' : (BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
      + sign_extend (m := 64) imm) 0 0#1) % 4#64 = 0 := by
    rw [← htgt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod]
    simpa using halign
  exact advance_of_ctrl (instruction.JALR (imm, .Regidx rs1, .Regidx 0#5))
    (BitVec.update (Word.toBitVec64 r.adapter.op_b_memory.prev_value
      + sign_extend (m := 64) imm) 0 0#1)
    (rcvPcOf (stateAccess r))
    (w.extractLsb' 0 8) (w.extractLsb' 8 8) (w.extractLsb' 16 8) (w.extractLsb' 24 8)
    hcfg hpcread hfetchReady
    (fun sc hsc => by rw [word_reassemble w]; exact hdecw sc hsc)
    (fun t hframe _hpcf hnpc hinit hcfgt => by
      have reached := execute_JALR_reaches imm rs1 0#5 (rcvPcOf (stateAccess r))
        (Word.toBitVec64 r.adapter.op_b_memory.prev_value) t hinit
        hcfgt.toValidMemConfig hnpc ((hframe rs1).trans hrs1) halign'
      rwa [ite_eq_left rfl] at reached)
    htgt hnowrite hnomem

/-- The load decoder recovers the register index and the signed immediate.
Both ordinary destinations and x0 must execute the same memory read. -/
private theorem advance_load {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    {value : BitVec 64} (width : word_width) (isU : Bool) (valid : loadWidthOK width isU = true)
    (cfg : SailConfigured s) (rom : RomLoaded prog s)
    (pc : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (bound : ValueOperandsBound r s) (decoded : decodedInROM prog (programAccess r).toRow)
    (opcode : r.opcode = ((loadOpcode width isU).toNat : ZMod p))
    (b : r.adapter.imm_b = 0) (c : r.adapter.imm_c = 1)
    (step : ∀ (imm : BitVec 12) (rs1 rd : BitVec 5) (t : SailState), SailConfigured t →
      t.get_reg? rs1 = some (Word.toBitVec64 r.adapter.op_b_memory.prev_value) →
      t.mem = s.mem → Word.toBitVec64 r.adapter.op_c = imm.signExtend 64 →
      runSail (execute (.LOAD (imm, .Regidx rs1, .Regidx rd, isU, width))) t =
        .ok (.Retire_Success ()) (if rd = 0#5 then t else
          {t with regs := t.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}))
    (result : Writeback r value)
    (straight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (low : (r.state.pc[0]).val < 2 ^ 16) (noMem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨w, imm, rs1, rd, fetch, decode, dst, index, offset⟩ :=
    decodesLoad' width isU valid decoded opcode c
  refine advance_value rd cfg rom pc fetch decode dst ?_ result straight low noMem
  intro t frame _ mem config
  refine step imm rs1 rd t config ((frame rs1).trans (read_register bound.1 b index)) mem ?_
  rw [show r.adapter.op_c = Word.ofBitVec64 (imm.signExtend 64) from offset, Word.toBitVec64_ofBitVec64]

/-- Commit the result of a 1-byte read. -/
theorem advance_of_load_width1 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (isU : Bool) (byte : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 1 isU).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte)
    (hval : Word.toBitVec64 r.rdWrite = extend_value isU byte)
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value isU byte)
    1 isU (by cases isU <;> decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width1 imm rs1 rd isU (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem)

/-- Commit the result of a 2-byte read. -/
theorem advance_of_load_width2 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (isU : Bool) (byte₀ byte₁ : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 2 isU).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_aligned : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat % 2 = 0)
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 2 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem₀ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte₀)
    (hmem₁ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1]? = some byte₁)
    (hval : Word.toBitVec64 r.rdWrite = extend_value isU (byte₁ ++ byte₀))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value isU (byte₁ ++ byte₀))
    2 isU (by cases isU <;> decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width2 imm rs1 rd isU (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte₀ byte₁ t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_aligned) (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem₀) (by rw [mem, ← offset]; exact hmem₁)

/-- Commit the result of a 4-byte read. -/
theorem advance_of_load_width4 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (isU : Bool) (byte₀ byte₁ byte₂ byte₃ : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 4 isU).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_aligned : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat % 4 = 0)
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 4 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem₀ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte₀)
    (hmem₁ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1]? = some byte₁)
    (hmem₂ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 2]? = some byte₂)
    (hmem₃ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 3]? = some byte₃)
    (hval : Word.toBitVec64 r.rdWrite = extend_value isU (byte₃ ++ byte₂ ++ byte₁ ++ byte₀))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value isU (byte₃ ++ byte₂ ++ byte₁ ++ byte₀))
    4 isU (by cases isU <;> decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width4 imm rs1 rd isU (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte₀ byte₁ byte₂ byte₃ t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_aligned) (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem₀) (by rw [mem, ← offset]; exact hmem₁)
    (by rw [mem, ← offset]; exact hmem₂) (by rw [mem, ← offset]; exact hmem₃)

/-- Commit the result of an 8-byte read. -/
theorem advance_of_load_width8 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (byte₀ byte₁ byte₂ byte₃ byte₄ byte₅ byte₆ byte₇ : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 8 false).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hnonX0 : r.adapter.op_a ≠ 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_aligned : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat % 8 = 0)
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 8 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem₀ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte₀)
    (hmem₁ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1]? = some byte₁)
    (hmem₂ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 2]? = some byte₂)
    (hmem₃ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 3]? = some byte₃)
    (hmem₄ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 4]? = some byte₄)
    (hmem₅ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 5]? = some byte₅)
    (hmem₆ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 6]? = some byte₆)
    (hmem₇ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 7]? = some byte₇)
    (hval : Word.toBitVec64 r.rdWrite
      = extend_value false (byte₇ ++ byte₆ ++ byte₅ ++ byte₄ ++ byte₃ ++ byte₂ ++ byte₁ ++ byte₀))
    (hwrites : r.commit.writesReg = true := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value false (byte₇ ++ byte₆ ++ byte₅ ++ byte₄ ++ byte₃ ++ byte₂ ++ byte₁ ++ byte₀))
    8 false (by decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.commit hnonX0 hwrites hval) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width8 imm rs1 rd false (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte₀ byte₁ byte₂ byte₃ byte₄ byte₅ byte₆ byte₇ t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_aligned) (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem₀) (by rw [mem, ← offset]; exact hmem₁)
    (by rw [mem, ← offset]; exact hmem₂) (by rw [mem, ← offset]; exact hmem₃)
    (by rw [mem, ← offset]; exact hmem₄) (by rw [mem, ← offset]; exact hmem₅)
    (by rw [mem, ← offset]; exact hmem₆) (by rw [mem, ← offset]; exact hmem₇)

/-- Discard the result of a 1-byte read. -/
theorem advance_of_load_x0_width1 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (isU : Bool) (byte : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 1 isU).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte)
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value isU byte)
    1 isU (by cases isU <;> decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width1 imm rs1 rd isU (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem)

/-- Discard the result of a 2-byte read. -/
theorem advance_of_load_x0_width2 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (isU : Bool) (byte₀ byte₁ : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 2 isU).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_aligned : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat % 2 = 0)
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 2 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem₀ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte₀)
    (hmem₁ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1]? = some byte₁)
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value isU (byte₁ ++ byte₀))
    2 isU (by cases isU <;> decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width2 imm rs1 rd isU (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte₀ byte₁ t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_aligned) (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem₀) (by rw [mem, ← offset]; exact hmem₁)

/-- Discard the result of a 4-byte read. -/
theorem advance_of_load_x0_width4 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (isU : Bool) (byte₀ byte₁ byte₂ byte₃ : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 4 isU).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_aligned : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat % 4 = 0)
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 4 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem₀ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte₀)
    (hmem₁ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1]? = some byte₁)
    (hmem₂ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 2]? = some byte₂)
    (hmem₃ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 3]? = some byte₃)
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value isU (byte₃ ++ byte₂ ++ byte₁ ++ byte₀))
    4 isU (by cases isU <;> decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width4 imm rs1 rd isU (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte₀ byte₁ byte₂ byte₃ t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_aligned) (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem₀) (by rw [mem, ← offset]; exact hmem₁)
    (by rw [mem, ← offset]; exact hmem₂) (by rw [mem, ← offset]; exact hmem₃)

/-- Discard the result of an 8-byte read. -/
theorem advance_of_load_x0_width8 {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (byte₀ byte₁ byte₂ byte₃ byte₄ byte₅ byte₆ byte₇ : BitVec 8)
    (hcfg : SailConfigured s) (hrom : RomLoaded prog s)
    (hpcread : s.regs.get? Register.PC = some (rcvPcOf (stateAccess r)))
    (hvalb : ValueOperandsBound r s)
    (hdecrom : decodedInROM prog (programAccess r).toRow)
    (hop : r.opcode = ((loadOpcode 8 false).toNat : ZMod p))
    (himmb : r.adapter.imm_b = 0) (himmc : r.adapter.imm_c = 1)
    (hopa0 : r.adapter.op_a = 0)
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h_aligned : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat % 8 = 0)
    (h_hi : (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 8 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat)
    (hmem₀ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat]? = some byte₀)
    (hmem₁ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 1]? = some byte₁)
    (hmem₂ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 2]? = some byte₂)
    (hmem₃ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 3]? = some byte₃)
    (hmem₄ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 4]? = some byte₄)
    (hmem₅ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 5]? = some byte₅)
    (hmem₆ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 6]? = some byte₆)
    (hmem₇ : s.mem[(Word.toBitVec64 r.adapter.op_b_memory.prev_value
        + Word.toBitVec64 r.adapter.op_c).toNat + 7]? = some byte₇)
    (hnowrite : r.commit.writesReg = false := by rfl)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_load (value := extend_value false (byte₇ ++ byte₆ ++ byte₅ ++ byte₄ ++ byte₃ ++ byte₂ ++ byte₁ ++ byte₀))
    8 false (by decide) hcfg hrom hpcread hvalb hdecrom hop himmb himmc ?_
    (.discard hopa0 hnowrite) hstraight hpc0 hnomem
  intro imm rs1 rd t config base mem offset
  exact execute_LOAD_reaches_width8 imm rs1 rd false (Word.toBitVec64 r.adapter.op_b_memory.prev_value)
    byte₀ byte₁ byte₂ byte₃ byte₄ byte₅ byte₆ byte₇ t config.init config.toValidMemConfig base
    (by rw [← offset]; exact h_aligned) (by rw [← offset]; exact h_hi) (by rw [← offset]; exact h_lo)
    (by rw [mem, ← offset]; exact hmem₀) (by rw [mem, ← offset]; exact hmem₁)
    (by rw [mem, ← offset]; exact hmem₂) (by rw [mem, ← offset]; exact hmem₃)
    (by rw [mem, ← offset]; exact hmem₄) (by rw [mem, ← offset]; exact hmem₅)
    (by rw [mem, ← offset]; exact hmem₆) (by rw [mem, ← offset]; exact hmem₇)

end SP1Clean.Advance
