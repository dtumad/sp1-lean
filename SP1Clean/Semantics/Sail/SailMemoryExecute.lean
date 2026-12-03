module

public import SP1Clean.Semantics.Sail.SailRetirement
import SP1Clean.Semantics.Sail.SailMemoryRead
import SP1Clean.Semantics.Sail.SailMemoryWrite
import SP1Clean.Semantics.Sail.SailExecuteDispatch

/-! # Official execute stages for ordinary memory instructions

The width-specific execute equations expose complete GPR or memory updates from the actual
registers and bytes. Both sparse replay and the per-chip advancement proofs use these equations.
-/

@[expose] public section

namespace SP1Clean.Advance
open SP1Clean Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions SP1Clean.Soundness.Target SP1Clean.TryStepReduction SP1Clean.SailMem

/-- **The width-1 `execute_LOAD` reaches `Retire_Success`.** From the quiescent memory config, the `rs1`
read (`reg_val`), the address bounds, and the single memory byte `data₀` at `reg_val + signExtend imm`,
`execute (.LOAD …)` (width 1) runs to `Retire_Success` writing only `rd` with `extend_value is_unsigned
data₀`. The load twin of `itype_execute_reaches`, built from `SailMem.run_vmem_read_of_width_1'`. The one
lemma that consumes the row's memory-read binding (`RefinesAt.mem` downstream). -/
theorem execute_LOAD_reaches_width1 (imm : BitVec 12) (rs1_idx rd_idx : BitVec 5) (is_unsigned : Bool)
    (reg_val : BitVec 64) (data₀ : BitVec 8) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some reg_val)
    (h_hi : (reg_val + BitVec.signExtend 64 imm).toNat + 1 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (reg_val + BitVec.signExtend 64 imm).toNat)
    (hmem₀ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat]? = some data₀) :
    (runSail (execute (.LOAD (imm, .Regidx rs1_idx, .Regidx rd_idx, is_unsigned, 1)))) t
      = .ok (ExecutionResult.Retire_Success ())
          (if rd_idx = 0#5 then t
           else {t with regs := (t.regs.insert (reg_idx_to_Register rd_idx)
             (bitVecToRegidxVal rd_idx (extend_value is_unsigned data₀)))}) := by
  have hse : (sign_extend imm : BitVec 64) = BitVec.signExtend 64 imm := by simp [sign_extend]
  have h_align' : is_aligned_vaddr (virtaddr.Virtaddr (reg_val + BitVec.signExtend 64 imm)) 1 = true := by
    rw [is_aligned_vaddr_iff_mod]; omega
  have h_in_range : range_subset (zero_extend (BitVec.addInt (reg_val + BitVec.signExtend 64 imm) 0))
      (to_bits 1) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true :=
    range_subset_sp1_pma _ 1 (by omega) h_lo h_hi
  have hread := run_vmem_read_of_width_1' rs1_idx reg_val (BitVec.signExtend 64 imm)
    data₀ t hs h_rs1 h_align' hconfig h_in_range hmem₀
  simp only at hread
  simp only [SailExecute.dispatch_LOAD, execute_LOAD, hse, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert]
  simp only [Int.toNat_one, Nat.reduceLeDiff, decide_true, ite_true]
  rw [run_bind_of_run t (FreeM.pure ()) () rfl]
  rw [run_bind_of_run t _ _ hread]
  rw [run_bind_of_run' t _ _ () (run_wX_bits (regidx.Regidx rd_idx) _)]
  rfl

/-- **The width-2 `execute_LOAD` reaches `Retire_Success`.** The `execute_LOAD_reaches_width1`
twin for a 2-byte (half-word) read: additionally requires 2-byte ALIGNMENT
(`(reg_val + signExtend imm) % 2 = 0`), and the loaded value is the little-endian half
`data₁ ++ data₀`. Built from `SailMem.run_vmem_read_of_width_2'`. -/
theorem execute_LOAD_reaches_width2 (imm : BitVec 12) (rs1_idx rd_idx : BitVec 5) (is_unsigned : Bool)
    (reg_val : BitVec 64) (data₀ data₁ : BitVec 8) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some reg_val)
    (h_aligned : (reg_val + BitVec.signExtend 64 imm).toNat % 2 = 0)
    (h_hi : (reg_val + BitVec.signExtend 64 imm).toNat + 2 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (reg_val + BitVec.signExtend 64 imm).toNat)
    (hmem₀ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat]? = some data₀)
    (hmem₁ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 1]? = some data₁) :
    (runSail (execute (.LOAD (imm, .Regidx rs1_idx, .Regidx rd_idx, is_unsigned, 2)))) t
      = .ok (ExecutionResult.Retire_Success ())
          (if rd_idx = 0#5 then t
           else {t with regs := (t.regs.insert (reg_idx_to_Register rd_idx)
             (bitVecToRegidxVal rd_idx (extend_value is_unsigned (data₁ ++ data₀))))}) := by
  have hse : (sign_extend imm : BitVec 64) = BitVec.signExtend 64 imm := by simp [sign_extend]
  have h_align' : is_aligned_vaddr (virtaddr.Virtaddr (reg_val + BitVec.signExtend 64 imm)) 2 = true := by
    rw [is_aligned_vaddr_iff_mod]; exact h_aligned
  have h_in_range : range_subset (zero_extend (BitVec.addInt (reg_val + BitVec.signExtend 64 imm) 0))
      (to_bits 2) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true :=
    range_subset_sp1_pma _ 2 (by omega) h_lo h_hi
  have hread := run_vmem_read_of_width_2' rs1_idx reg_val (BitVec.signExtend 64 imm)
    data₀ data₁ t hs h_rs1 h_align' hconfig h_in_range hmem₀ hmem₁
  simp only at hread
  simp only [SailExecute.dispatch_LOAD, execute_LOAD, hse, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert]
  rw [show Int.toNat 2 = 2 from rfl]
  simp only [Nat.reduceLeDiff, decide_true, ite_true]
  rw [run_bind_of_run t (FreeM.pure ()) () rfl]
  rw [run_bind_of_run t _ _ hread]
  rw [run_bind_of_run' t _ _ () (run_wX_bits (regidx.Regidx rd_idx) _)]
  rfl

/-- **The width-4 `execute_LOAD` reaches `Retire_Success`.** The 4-byte (word) read twin:
requires 4-byte ALIGNMENT, loads the little-endian word `data₃ ++ data₂ ++ data₁ ++ data₀`.
Built from `SailMem.run_vmem_read_of_width_4'`. -/
theorem execute_LOAD_reaches_width4 (imm : BitVec 12) (rs1_idx rd_idx : BitVec 5) (is_unsigned : Bool)
    (reg_val : BitVec 64) (data₀ data₁ data₂ data₃ : BitVec 8) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some reg_val)
    (h_aligned : (reg_val + BitVec.signExtend 64 imm).toNat % 4 = 0)
    (h_hi : (reg_val + BitVec.signExtend 64 imm).toNat + 4 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (reg_val + BitVec.signExtend 64 imm).toNat)
    (hmem₀ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat]? = some data₀)
    (hmem₁ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 1]? = some data₁)
    (hmem₂ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 2]? = some data₂)
    (hmem₃ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 3]? = some data₃) :
    (runSail (execute (.LOAD (imm, .Regidx rs1_idx, .Regidx rd_idx, is_unsigned, 4)))) t
      = .ok (ExecutionResult.Retire_Success ())
          (if rd_idx = 0#5 then t
           else {t with regs := (t.regs.insert (reg_idx_to_Register rd_idx)
             (bitVecToRegidxVal rd_idx (extend_value is_unsigned (data₃ ++ data₂ ++ data₁ ++ data₀))))}) := by
  have hse : (sign_extend imm : BitVec 64) = BitVec.signExtend 64 imm := by simp [sign_extend]
  have h_align' : is_aligned_vaddr (virtaddr.Virtaddr (reg_val + BitVec.signExtend 64 imm)) 4 = true := by
    rw [is_aligned_vaddr_iff_mod]; exact h_aligned
  have h_in_range : range_subset (zero_extend (BitVec.addInt (reg_val + BitVec.signExtend 64 imm) 0))
      (to_bits 4) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true :=
    range_subset_sp1_pma _ 4 (by omega) h_lo h_hi
  have hread := run_vmem_read_of_width_4' rs1_idx reg_val (BitVec.signExtend 64 imm)
    data₀ data₁ data₂ data₃ t hs h_rs1 h_align' hconfig h_in_range hmem₀ hmem₁ hmem₂ hmem₃
  simp only at hread
  simp only [SailExecute.dispatch_LOAD, execute_LOAD, hse, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert]
  rw [show Int.toNat 4 = 4 from rfl]
  simp only [Nat.reduceLeDiff, decide_true, ite_true]
  rw [run_bind_of_run t (FreeM.pure ()) () rfl]
  rw [run_bind_of_run t _ _ hread]
  rw [run_bind_of_run' t _ _ () (run_wX_bits (regidx.Regidx rd_idx) _)]
  rfl

/-- **The width-8 `execute_LOAD` reaches `Retire_Success`.** The 8-byte (double-word) read twin:
requires 8-byte ALIGNMENT, loads the little-endian word `data₇ ++ … ++ data₀`.
Built from `SailMem.run_vmem_read_of_width_8'`. -/
theorem execute_LOAD_reaches_width8 (imm : BitVec 12) (rs1_idx rd_idx : BitVec 5) (is_unsigned : Bool)
    (reg_val : BitVec 64) (data₀ data₁ data₂ data₃ data₄ data₅ data₆ data₇ : BitVec 8) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some reg_val)
    (h_aligned : (reg_val + BitVec.signExtend 64 imm).toNat % 8 = 0)
    (h_hi : (reg_val + BitVec.signExtend 64 imm).toNat + 8 ≤ 2 ^ 48)
    (h_lo : 2 ^ 16 ≤ (reg_val + BitVec.signExtend 64 imm).toNat)
    (hmem₀ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat]? = some data₀)
    (hmem₁ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 1]? = some data₁)
    (hmem₂ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 2]? = some data₂)
    (hmem₃ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 3]? = some data₃)
    (hmem₄ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 4]? = some data₄)
    (hmem₅ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 5]? = some data₅)
    (hmem₆ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 6]? = some data₆)
    (hmem₇ : t.mem[(reg_val + BitVec.signExtend 64 imm).toNat + 7]? = some data₇) :
    (runSail (execute (.LOAD (imm, .Regidx rs1_idx, .Regidx rd_idx, is_unsigned, 8)))) t
      = .ok (ExecutionResult.Retire_Success ())
          (if rd_idx = 0#5 then t
           else {t with regs := (t.regs.insert (reg_idx_to_Register rd_idx)
             (bitVecToRegidxVal rd_idx (extend_value is_unsigned
               (data₇ ++ data₆ ++ data₅ ++ data₄ ++ data₃ ++ data₂ ++ data₁ ++ data₀))))}) := by
  have hse : (sign_extend imm : BitVec 64) = BitVec.signExtend 64 imm := by simp [sign_extend]
  have h_align' : is_aligned_vaddr (virtaddr.Virtaddr (reg_val + BitVec.signExtend 64 imm)) 8 = true := by
    rw [is_aligned_vaddr_iff_mod]; exact h_aligned
  have h_in_range : range_subset (zero_extend (BitVec.addInt (reg_val + BitVec.signExtend 64 imm) 0))
      (to_bits 8) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true :=
    range_subset_sp1_pma _ 8 (by omega) h_lo h_hi
  have hread := run_vmem_read_of_width_8' rs1_idx reg_val (BitVec.signExtend 64 imm)
    data₀ data₁ data₂ data₃ data₄ data₅ data₆ data₇ t hs h_rs1 h_align' hconfig h_in_range
    hmem₀ hmem₁ hmem₂ hmem₃ hmem₄ hmem₅ hmem₆ hmem₇
  simp only at hread
  simp only [SailExecute.dispatch_LOAD, execute_LOAD, hse, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert]
  rw [show Int.toNat 8 = 8 from rfl]
  simp only [Nat.reduceLeDiff, decide_true, ite_true]
  rw [run_bind_of_run t (FreeM.pure ()) () rfl]
  rw [run_bind_of_run t _ _ hread]
  rw [run_bind_of_run' t _ _ () (run_wX_bits (regidx.Regidx rd_idx) _)]
  rfl

/-- **The STORE execute stage reaches `Retire_Success`** (width 1). `execute (.STORE …)` on a
state `t` whose `rs1` (base) / `rs2` (value source) reads are known, and whose store address is
1-aligned / fits / in the SP1 PMA window, runs to `Retire_Success` writing ONLY memory: the low
byte of `rs2` (`extractLsb rs2_val 7 0`) at the byte address `(rs1_val + signExtend imm).toNat`,
leaving every register (incl. the staged `nextPC = pc+4`) untouched. The store `hexec` the ladder
needs — the memory twin of the register-writing `*_execute_reaches`. Reduces via
`SailMem.run_vmem_write_of_width_1` (the width-1 fold already collapses `writeBytes` to a single
`mem.insert`, so no general fold lemma is needed for width 1). -/
theorem execute_STORE_reaches (imm : BitVec 12) (rs1_idx rs2_idx : BitVec 5)
    (rs1_val rs2_val : BitVec 64) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some rs1_val) (h_rs2 : t.get_reg? rs2_idx = some rs2_val)
    (h_aligned : is_aligned_vaddr (virtaddr.Virtaddr (rs1_val + sign_extend (m := 64) imm)) 1 = true)
    (h_in_range : range_subset (zero_extend (BitVec.addInt (rs1_val + sign_extend (m := 64) imm) 0))
      (to_bits 1) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true) :
    (runSail (execute (.STORE (imm, .Regidx rs2_idx, .Regidx rs1_idx, 1)))) t
      = .ok (ExecutionResult.Retire_Success ())
          { t with mem := t.mem.insert (rs1_val + sign_extend (m := 64) imm).toNat (Sail.BitVec.extractLsb rs2_val 7 0) } := by
  have hwrite := run_vmem_write_of_width_1 rs1_idx rs1_val (sign_extend (m := 64) imm)
    (Sail.BitVec.extractLsb rs2_val 7 0) t hs h_rs1 h_aligned hconfig h_in_range
  simp only [SailExecute.dispatch_STORE]
  simp [execute_STORE, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert, show (FreeM.pure () : SailM Unit) = pure () from rfl, h_rs2, hwrite,
    RETIRE_SUCCESS]

/-- **The width-2 `execute_STORE` reaches `Retire_Success`** (SH). The `execute_STORE_reaches` (width 1)
twin: additionally requires 2-byte ALIGNMENT, and writes the low half `rs2[15:0]` as two little-endian
bytes at `[addr, addr+1]`, leaving every register (incl. the staged `nextPC = pc+4`) untouched. Reduces
via `SailMem.run_vmem_write_of_width_2` (whose 2-deep `mem.insert` fold this exposes verbatim). -/
theorem execute_STORE_reaches_width2 (imm : BitVec 12) (rs1_idx rs2_idx : BitVec 5)
    (rs1_val rs2_val : BitVec 64) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some rs1_val) (h_rs2 : t.get_reg? rs2_idx = some rs2_val)
    (h_aligned : is_aligned_vaddr (virtaddr.Virtaddr (rs1_val + sign_extend (m := 64) imm)) 2 = true)
    (h_in_range : range_subset (zero_extend (BitVec.addInt (rs1_val + sign_extend (m := 64) imm) 0))
      (to_bits 2) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true) :
    (runSail (execute (.STORE (imm, .Regidx rs2_idx, .Regidx rs1_idx, 2)))) t
      = .ok (ExecutionResult.Retire_Success ())
          { t with mem := ((t.mem.insert (rs1_val + sign_extend (m := 64) imm).toNat
              (BitVec.ofNat 8 (Sail.BitVec.extractLsb rs2_val 15 0).toNat)).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 1)
              (BitVec.ofNat 8 ((Sail.BitVec.extractLsb rs2_val 15 0).toNat >>> 8))) } := by
  have hwrite := run_vmem_write_of_width_2 rs1_idx rs1_val (sign_extend (m := 64) imm)
    (Sail.BitVec.extractLsb rs2_val 15 0) t hs h_rs1 h_aligned hconfig h_in_range
  simp only [SailExecute.dispatch_STORE]
  simp [execute_STORE, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert, show (FreeM.pure () : SailM Unit) = pure () from rfl, h_rs2, hwrite,
    RETIRE_SUCCESS]

/-- **The width-4 `execute_STORE` reaches `Retire_Success`** (SW). The 4-byte (word) twin: requires
4-byte ALIGNMENT, writes `rs2[31:0]` as four little-endian bytes at `[addr … addr+3]`, leaving every
register untouched. Reduces via `SailMem.run_vmem_write_of_width_4` (4-deep `mem.insert` fold). -/
theorem execute_STORE_reaches_width4 (imm : BitVec 12) (rs1_idx rs2_idx : BitVec 5)
    (rs1_val rs2_val : BitVec 64) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some rs1_val) (h_rs2 : t.get_reg? rs2_idx = some rs2_val)
    (h_aligned : is_aligned_vaddr (virtaddr.Virtaddr (rs1_val + sign_extend (m := 64) imm)) 4 = true)
    (h_in_range : range_subset (zero_extend (BitVec.addInt (rs1_val + sign_extend (m := 64) imm) 0))
      (to_bits 4) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true) :
    (runSail (execute (.STORE (imm, .Regidx rs2_idx, .Regidx rs1_idx, 4)))) t
      = .ok (ExecutionResult.Retire_Success ())
          { t with mem := ((((t.mem.insert (rs1_val + sign_extend (m := 64) imm).toNat
              (BitVec.ofNat 8 (Sail.BitVec.extractLsb rs2_val 31 0).toNat)).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 1)
              (BitVec.ofNat 8 ((Sail.BitVec.extractLsb rs2_val 31 0).toNat >>> 8))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 2)
              (BitVec.ofNat 8 ((Sail.BitVec.extractLsb rs2_val 31 0).toNat >>> 16))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 3)
              (BitVec.ofNat 8 ((Sail.BitVec.extractLsb rs2_val 31 0).toNat >>> 24))) } := by
  have hwrite := run_vmem_write_of_width_4 rs1_idx rs1_val (sign_extend (m := 64) imm)
    (Sail.BitVec.extractLsb rs2_val 31 0) t hs h_rs1 h_aligned hconfig h_in_range
  simp only [SailExecute.dispatch_STORE]
  simp [execute_STORE, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert, show (FreeM.pure () : SailM Unit) = pure () from rfl, h_rs2, hwrite,
    RETIRE_SUCCESS]

/-- **The width-8 `execute_STORE` reaches `Retire_Success`** (SD). The 8-byte (double-word) twin:
requires 8-byte ALIGNMENT, writes the full 64-bit `rs2` as eight little-endian bytes at
`[addr … addr+7]`, leaving every register untouched. Reduces via `SailMem.run_vmem_write_of_width_8`
(8-deep `mem.insert` fold); the `extractLsb rs2 63 0` collapses to `rs2` (`hext`). -/
theorem execute_STORE_reaches_width8 (imm : BitVec 12) (rs1_idx rs2_idx : BitVec 5)
    (rs1_val rs2_val : BitVec 64) (t : SailState)
    (hs : t.isInitialized) (hconfig : SailState.isValidMemConfig t hs)
    (h_rs1 : t.get_reg? rs1_idx = some rs1_val) (h_rs2 : t.get_reg? rs2_idx = some rs2_val)
    (h_aligned : is_aligned_vaddr (virtaddr.Virtaddr (rs1_val + sign_extend (m := 64) imm)) 8 = true)
    (h_in_range : range_subset (zero_extend (BitVec.addInt (rs1_val + sign_extend (m := 64) imm) 0))
      (to_bits 8) (2#64 ^ 16) (2#64 ^ 48 - 2#64 ^ 16) = true) :
    (runSail (execute (.STORE (imm, .Regidx rs2_idx, .Regidx rs1_idx, 8)))) t
      = .ok (ExecutionResult.Retire_Success ())
          { t with mem := ((((((((t.mem.insert (rs1_val + sign_extend (m := 64) imm).toNat
              (BitVec.ofNat 8 rs2_val.toNat)).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 1)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 8))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 2)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 16))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 3)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 24))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 4)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 32))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 5)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 40))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 6)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 48))).insert
              ((rs1_val + sign_extend (m := 64) imm).toNat + 7)
              (BitVec.ofNat 8 (rs2_val.toNat >>> 56))) } := by
  have hwrite := run_vmem_write_of_width_8 rs1_idx rs1_val (sign_extend (m := 64) imm)
    rs2_val t hs h_rs1 h_aligned hconfig h_in_range
  have hext : Sail.BitVec.extractLsb rs2_val 63 0 = rs2_val := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
  simp only [SailExecute.dispatch_STORE]
  simp [execute_STORE, LeanRV64D.Functions.xlen_bytes, PreSail.sail_assert, show (FreeM.pure () : SailM Unit) = pure () from rfl, h_rs2, hext, hwrite,
    RETIRE_SUCCESS]

end SP1Clean.Advance
