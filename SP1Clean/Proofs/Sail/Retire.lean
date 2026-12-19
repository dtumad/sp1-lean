/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.RowEffectDefs
public import SP1Clean.Semantics.Sail.SailExecuteFrame
public import SP1Clean.Semantics.ISA.RV64
public import SP1Clean.Semantics.Sail.SailPure
import SP1Clean.Proofs.Sail.Store

/-! # Retiring a row through Sail

The execute stage must produce the committed successor, GPR values and memory.
The common retirement frame supplies the register and simulator bookkeeping.
These proofs keep the exact transition and the complete row effect together.
-/

public section

open LeanRV64D
namespace SP1Clean.Advance

open SP1Clean Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions
open SP1Clean.Soundness SP1Clean.Semantics SP1Clean.Trace
open SP1Clean.TryStepReduction
open SP1Clean.SailMem

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- RISC-V addition has the same operand order on the chip and Sail sides. -/
theorem rv64add_eq_execute_RTYPE_pure (a b : BitVec 64) :
    RV64.add b a = execute_RTYPE_pure a b rop.ADD := by
  simp [RV64.add, execute_RTYPE_pure]

/-- A committed five-bit destination reconstructs the decoded register index. -/
theorem ofNat_val_eq_of_cast {rd : BitVec 5} {op_a : ZMod p} (hrd : (rd.toNat : ZMod p) = op_a) :
    BitVec.ofNat 5 op_a.val = rd := by
  rw [← hrd]
  have hp : (2:ℕ) ^ 17 < p := Fact.out
  rw [ZMod.val_natCast_of_lt (by have := rd.isLt; omega)]
  simp [BitVec.ofNat_toNat]

/-- The low-limb bound rules out field wrap on a sequential PC increment. -/
theorem sndPc_straightline (r : Trace.RowView (ZMod p))
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (h0 : (r.state.pc[0]).val < 2 ^ 16) :
    sndPcOf (stateAccess r) = rcvPcOf (stateAccess r) + 4#64 := by
  have hp : (2:ℕ) ^ 17 < p := Fact.out
  have hv4 : (4 : ZMod p).val = 4 := val_4_zmod_p
  have e0 : (r.state.pc[0] + 4 : ZMod p).val = (r.state.pc[0]).val + 4 := by
    rw [ZMod.val_add, hv4, Nat.mod_eq_of_lt (by omega)]
  simp only [sndPcOf, rcvPcOf, stateAccess, pcBitsOfVals, hstraight,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, e0]
  rw [show (r.state.pc[0]).val + 4 + (r.state.pc[1]).val * 2 ^ 16 + (r.state.pc[2]).val * 2 ^ 32
        = ((r.state.pc[0]).val + (r.state.pc[1]).val * 2 ^ 16 + (r.state.pc[2]).val * 2 ^ 32) + 4 from by ring,
     BitVec.ofNat_add]

/-! ## Register and program counter facts -/

/-- **Register read-back.** The value `wX_bits`/`execute` writes to a non-`x0` register `rd` reads back
through `get_reg?` — the `bitVecToRegidxVal`/`reg_idx_must_64` casts cancel. This is the `RowEffect.regs`
rd-write clause.

The two `▸` casts are cancelled **explicitly** (`eqRec_eq_cast` → `cast_eq_iff_heq` →
`cast_heq`) rather than by `grind`: `grind` has to whnf through `reg_idx_must_64`'s 31-arm
`match` on `Register`, and that single call was the sole owner of this file's former file-scope
heartbeat ceiling — the same dependent-cast hazard `Semantics/Sail/SailWrap.lean` documents at its
`acLt` fix. -/
theorem get_reg?_writeBack (s : SailState) (rd : BitVec 5) (rd_ne : rd ≠ 0#5) (v : BitVec 64) :
    SailState.get_reg? ({s with regs := s.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd v)}) rd
      = some v := by
  simp only [SailState.get_reg?, Std.ExtDHashMap.get?_insert_self, ite_eq_right (show ¬(rd = 0) from rd_ne),
    bitVecToRegidxVal]
  simp only [eqRec_eq_cast]
  apply cast_eq_iff_heq.mpr
  congr 1
  · exact reg_idx_must_64 rd
  · exact cast_heq _ v

/-- `reg_idx_to_Register` is injective on **nonzero** indices — it collides only at `0#5`/`31#5` (both map
to `x31`, the default arm), and `x0` is hardwired-`some 0` in `get_reg?` so that collision is inert. -/
theorem reg_idx_to_Register_ne (idx rd : BitVec 5) (hi : idx ≠ 0#5) (hr : rd ≠ 0#5) (hne : idx ≠ rd) :
    reg_idx_to_Register rd ≠ reg_idx_to_Register idx := by
  revert idx rd; decide

/-! ## From execute-stage updates to row effects -/

/-- The three architectural outputs of a row seen immediately after execution.
The Sail tail copies the staged successor to PC and preserves the two banks. -/
private structure Committed (r : Trace.RowView (ZMod p)) (source post : SailState) : Prop where
  pc : post.regs.get? Register.nextPC = some (sndPcOf (stateAccess r))
  registers : ∀ i : BitVec 5, post.get_reg? i =
    if r.commit.writesReg = true ∧ (i.toNat : ZMod p) = r.adapter.op_a
    then some (Word.toBitVec64 r.rdWrite) else source.get_reg? i
  memory : post.mem = r.commit.memWrite.elim source.mem (fun store => store.writeTo source.mem)

/-- Transport the committed values through the actual retirement frame. This is
where a single write to memory becomes the covered and untouched byte guarantees. -/
private theorem Committed.retire {prog : GuestProgram} {r : Trace.RowView (ZMod p)}
    {source staged post target : SailState} (updates : Committed r source post)
    (cfg : SailConfigured source) (kept : ExecuteFrame staged post)
    (frame : RetirementFrame source staged post target) : RowEffect prog r source target := by
  obtain ⟨book, runtime⟩ := frame.bookkeeping kept
  refine
    { normal := frame.normal, pc := frame.committed.trans updates.pc
      regs := ?_, mem := ?_, init := fun _ => frame.configured.init, cfg := fun _ => frame.configured
      runtime := ⟨runtime.cycles, runtime.output⟩
      otherRegs := ?_, interrupts := book.interrupts, eventIndex := book.eventIndex
      nextPC := frame.nextPC, retirement := ?_ }
  · split_ifs with write
    · constructor
      · intro i selected
        rw [frame.registers, updates.registers, ite_eq_left ⟨write, selected⟩]
      · intro i other
        rw [frame.registers, updates.registers, ite_eq_right (fun h => other h.2)]
    · intro i
      rw [frame.registers, updates.registers, ite_eq_right (fun h => write h.1)]
  · constructor
    · intro silent a
      rw [frame.memory, updates.memory, silent]
      rfl
    · intro store written
      rw [frame.memory, updates.memory, written]
      exact ⟨store.read_writeTo _, store.read_writeTo_outside _⟩
  · intro reg pc next counter flag pending event general
    apply runtime.registers
    simp only [SailSnapshot.executionRegister, decide_eq_false_iff_not, not_or, not_exists, not_and]
    exact ⟨pc, next, counter, flag, pending, event, fun i _ => general i⟩
  · refine ⟨retirementEnabled source, ?_, book.flag, ?_⟩
    · have decision := run_should_inc_minstret source cfg.init Privilege.Machine
      exact (retirementEnabled_of_run decision).symm ▸ decision
    · rw [book.counter]
      cases retirementEnabled source <;> simp [BitVec.addInt]

private theorem advance_committed {prog : GuestProgram} {r : Trace.RowView (ZMod p)}
    {s : SailState} {pc : BitVec 64} {I : instruction} {a b c d : BitVec 8}
    (cfg : SailConfigured s) (atSource : s.regs.get? Register.PC = some pc)
    (fetch : FetchReady s pc a b c d)
    (decode : ConfiguredDecode (d ++ c ++ b ++ a) I)
    (step : ∀ t : SailState, SailConfigured t → (∀ i, t.get_reg? i = s.get_reg? i) →
      t.regs.get? Register.PC = s.regs.get? Register.PC → t.mem = s.mem →
      t.regs.get? Register.nextPC = some (pc + 4#64) → ∃ u,
      runSail (execute I) t = .ok (.Retire_Success ()) u ∧ SailConfigured u ∧
        ExecuteFrame t u ∧ Committed r s u) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  obtain ⟨target, _, _, frame, kept, updates⟩ :=
    retire_of_fetch cfg fetch decode (fun t u => ExecuteFrame t u ∧ Committed r s u)
      (fun t config regs mem _ atPc => step t config regs (atPc.trans atSource.symm) mem)
  exact ⟨target, frame.step, updates.retire cfg kept frame⟩

private theorem commit_write {s t : SailState} {r : Trace.RowView (ZMod p)}
    (cfg : SailConfigured t) (regs : ∀ i, t.get_reg? i = s.get_reg? i)
    (pc : t.regs.get? Register.nextPC = some (sndPcOf (stateAccess r))) (mem : t.mem = s.mem)
    {rd : BitVec 5} {value : BitVec 64} (nonzero : rd ≠ 0#5) (dst : (rd.toNat : ZMod p) = r.adapter.op_a)
    (valueEq : Word.toBitVec64 r.rdWrite = value)
    (writes : r.commit.writesReg = true) (noMem : r.commit.memWrite = none) :
    let u := {t with regs := t.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)}
    SailConfigured u ∧ ExecuteFrame t u ∧ Committed r s u := by
  have config := SailConfigured.writeGPR cfg rd value
  have frame := writeGPR_frame t rd value
  have keep := writeGPR_nextPC t rd value
  rw [ite_eq_right (show rd ≠ 0 from nonzero)] at config
  rw [ite_eq_right nonzero] at frame keep
  refine ⟨config, frame.executeFrame, keep.trans pc, ?_, ?_⟩
  · intro i
    split_ifs with selected
    · obtain rfl : i = rd := (ofNat_val_eq_of_cast selected.2).symm.trans (ofNat_val_eq_of_cast dst)
      rw [get_reg?_writeBack _ _ nonzero, valueEq]
    · have different : i ≠ rd := by
        rintro rfl
        exact selected ⟨writes, dst⟩
      by_cases zero : i = 0#5
      · subst i
        simp [SailState.get_reg?]
      · exact (SailState.get_reg?_insert_of_ne (reg_idx_to_Register_ne i rd zero nonzero different)).trans
          (regs i)
  · rw [noMem]
    exact mem

private theorem commit_no_write {s t : SailState} {r : Trace.RowView (ZMod p)}
    (regs : ∀ i, t.get_reg? i = s.get_reg? i)
    (pc : t.regs.get? Register.nextPC = some (sndPcOf (stateAccess r)))
    (mem : t.mem = r.commit.memWrite.elim s.mem (fun store => store.writeTo s.mem))
    (silent : r.commit.writesReg = false) : Committed r s t :=
  ⟨pc, fun i => by rw [ite_eq_right (fun h => Bool.false_ne_true (silent.symm.trans h.1)), regs], mem⟩

/-- A straight-line read may depend on every byte of the incoming memory. -/
theorem advance_load_core {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (rd : BitVec 5) (value : BitVec 64) (pc : BitVec 64)
    (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc) (hrcv : pc = rcvPcOf (stateAccess r))
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.mem = s.mem →
      t.isInitialized → SailConfigured t →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ())
        {t with regs := t.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)})
    (hrd_ne : rd ≠ 0#5) (hrd_a : (rd.toNat : ZMod p) = r.adapter.op_a)
    (hval : Word.toBitVec64 r.rdWrite = value)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hwrites : r.commit.writesReg = true)
    (hnomem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_committed (I := I) cfg hpc hfetch hdecgen ?_
  intro t valid regs atPc mem next
  refine ⟨_, hexec t regs atPc mem valid.init valid,
    commit_write valid regs ?_ mem hrd_ne hrd_a hval hwrites hnomem⟩
  rw [sndPc_straightline r hstraight hpc0, ← hrcv]
  exact next

/-- A load into x0 still executes, reads memory and advances the PC. -/
theorem advance_load_x0_core {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (pc : BitVec 64) (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc) (hrcv : pc = rcvPcOf (stateAccess r))
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.mem = s.mem →
      t.isInitialized → SailConfigured t →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ()) t)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hnowrite : r.commit.writesReg = false)
    (hnomem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_committed (I := I) cfg hpc hfetch hdecgen ?_
  intro t valid regs atPc mem next
  refine ⟨_, hexec t regs atPc mem valid.init valid, valid, .refl _,
    commit_no_write regs ?_ (by rw [hnomem]; exact mem) hnowrite⟩
  rw [sndPc_straightline r hstraight hpc0, ← hrcv]
  exact next

/-- Register arithmetic does not require a memory observation. -/
theorem advance_write_core {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (rd : BitVec 5) (value : BitVec 64) (pc : BitVec 64)
    (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc) (hrcv : pc = rcvPcOf (stateAccess r))
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.isInitialized →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ())
        {t with regs := t.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value)})
    (hrd_ne : rd ≠ 0#5) (hrd_a : (rd.toNat : ZMod p) = r.adapter.op_a)
    (hval : Word.toBitVec64 r.rdWrite = value)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hwrites : r.commit.writesReg = true)
    (hnomem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  exact advance_load_core I rd value pc data₀ data₁ data₂ data₃ cfg hpc hrcv hfetch hdecgen
    (fun t regs atPc _ initialized _ => hexec t regs atPc initialized)
    hrd_ne hrd_a hval hstraight hpc0 hwrites hnomem

/-- A discarded arithmetic result leaves the architectural registers intact. -/
theorem advance_alu_x0_core {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (pc : BitVec 64) (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc) (hrcv : pc = rcvPcOf (stateAccess r))
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.isInitialized → SailConfigured t →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ()) t)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hnowrite : r.commit.writesReg = false)
    (hnomem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  exact advance_load_x0_core I pc data₀ data₁ data₂ data₃ cfg hpc hrcv hfetch hdecgen
    (fun t regs atPc _ => hexec t regs atPc) hstraight hpc0 hnowrite hnomem

/-- A jump stages its destination before committing the link register. -/
theorem advance_jump_core {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (rd : BitVec 5) (target link pc : BitVec 64)
    (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc)
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.regs.get? Register.nextPC = some (pc + 4#64) →
      t.isInitialized → SailConfigured t →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ())
        {t with regs := ((t.regs.insert Register.nextPC target).insert
          (reg_idx_to_Register rd) (bitVecToRegidxVal rd link))})
    (hrd_ne : rd ≠ 0#5) (hrd_a : (rd.toNat : ZMod p) = r.adapter.op_a)
    (hval : Word.toBitVec64 r.rdWrite = link)
    (htgt : sndPcOf (stateAccess r) = target)
    (hwrites : r.commit.writesReg = true)
    (hnomem : r.commit.memWrite = none) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_committed (I := I) cfg hpc hfetch hdecgen ?_
  intro t valid regs atPc mem next
  let base : SailState := {t with regs := t.regs.insert Register.nextPC target}
  have observed : ∀ i, base.get_reg? i = s.get_reg? i := by
    intro i
    exact (SailState.get_reg?_insert_of_ne (s := t) (reg := Register.nextPC)
      (by unfold reg_idx_to_Register; split <;> decide)).trans (regs i)
  have staged : base.regs.get? Register.nextPC = some (sndPcOf (stateAccess r)) := by
    rw [htgt, Std.ExtDHashMap.get?_insert_self]
  obtain ⟨config, held, updates⟩ := commit_write (SailConfigured.writeNextPC valid target)
    observed staged mem hrd_ne hrd_a hval hwrites hnomem
  exact ⟨_, hexec t regs atPc next valid.init valid, config,
    (writeNextPC_frame t target).executeFrame.trans held, updates⟩

/-- A branch or a jump to x0 updates the successor without a register write. -/
theorem advance_of_ctrl {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (target pc : BitVec 64)
    (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc)
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.regs.get? Register.nextPC = some (pc + 4#64) →
      t.isInitialized → SailConfigured t →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ())
        {t with regs := t.regs.insert Register.nextPC target})
    (htgt : sndPcOf (stateAccess r) = target)
    (hnowrite : r.commit.writesReg = false)
    (hnomem : r.commit.memWrite = none := by rfl) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_committed (I := I) cfg hpc hfetch hdecgen ?_
  intro t valid regs atPc mem next
  let base : SailState := {t with regs := t.regs.insert Register.nextPC target}
  have observed : ∀ i, base.get_reg? i = s.get_reg? i := by
    intro i
    exact (SailState.get_reg?_insert_of_ne (s := t) (reg := Register.nextPC)
      (by unfold reg_idx_to_Register; split <;> decide)).trans (regs i)
  have staged : base.regs.get? Register.nextPC = some (sndPcOf (stateAccess r)) := by
    rw [htgt, Std.ExtDHashMap.get?_insert_self]
  exact ⟨_, hexec t regs atPc next valid.init valid, SailConfigured.writeNextPC valid target,
    (writeNextPC_frame t target).executeFrame,
    commit_no_write observed staged (by rw [hnomem]; exact mem) hnowrite⟩

/-- A store changes exactly the bytes covered by the committed address interval. -/
theorem advance_of_store {prog : GuestProgram} {r : Trace.RowView (ZMod p)} {s : SailState}
    (I : instruction) (pc : BitVec 64) (mw : Trace.MemWrite (ZMod p))
    (writeMem : Std.ExtHashMap Nat (BitVec 8) → Std.ExtHashMap Nat (BitVec 8))
    (data₀ data₁ data₂ data₃ : BitVec 8)
    (cfg : SailConfigured s)
    (hpc : s.regs.get? Register.PC = some pc) (hrcv : pc = rcvPcOf (stateAccess r))
    (hfetch : FetchReady s pc data₀ data₁ data₂ data₃)
    (hdecgen : ∀ sc : SailState, SailConfigured sc →
      (runSail (ext_decode (data₃ ++ data₂ ++ data₁ ++ data₀))) sc = .ok I sc)
    (hexec : ∀ t : SailState, (∀ idx : BitVec 5, SailState.get_reg? t idx = SailState.get_reg? s idx) →
      t.regs.get? Register.PC = s.regs.get? Register.PC →
      t.isInitialized → SailConfigured t →
      (runSail (execute I)) t = .ok (ExecutionResult.Retire_Success ())
        {t with mem := writeMem t.mem})
    (hcov : ∀ a : ℕ, mw.covers a → (writeMem s.mem).get? a = some (mw.byteAt a))
    (hncov : ∀ a : ℕ, ¬ mw.covers a → (writeMem s.mem).get? a = s.mem.get? a)
    (hstraight : r.next_pc = #v[r.state.pc[0] + 4, r.state.pc[1], r.state.pc[2]])
    (hpc0 : (r.state.pc[0]).val < 2 ^ 16)
    (hnowrite : r.commit.writesReg = false)
    (hmw : r.commit.memWrite = some mw) :
    ∃ s', SailStep s s' ∧ RowEffect prog r s s' := by
  refine advance_committed (I := I) cfg hpc hfetch hdecgen ?_
  intro t valid regs atPc mem next
  let post : SailState := {t with mem := writeMem t.mem}
  have validPost : SailConfigured post := SailConfigured.congr valid valid.init (fun _ _ => rfl)
  have stored : post.mem = r.commit.memWrite.elim s.mem (fun store => store.writeTo s.mem) := by
    rw [hmw]
    change writeMem t.mem = mw.writeTo s.mem
    rw [mem]
    apply Std.ExtHashMap.ext_getElem?
    intro a
    by_cases inside : mw.covers a
    · exact (hcov a inside).trans (mw.read_writeTo _ a inside).symm
    · exact (hncov a inside).trans (mw.read_writeTo_outside _ a inside).symm
  refine ⟨post, hexec t regs atPc valid.init valid, validPost, ⟨fun _ _ => rfl, rfl, rfl⟩,
    commit_no_write (t := post) regs ?_ stored hnowrite⟩
  rw [sndPc_straightline r hstraight hpc0, ← hrcv]
  exact next

end SP1Clean.Advance
