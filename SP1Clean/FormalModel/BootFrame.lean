import SP1Clean.FormalModel.BootClaim
import SP1Clean.FormalModel.ShardHeader

/-! # Writable Sail registers at a boot endpoint

The supplied words cover x1 through x31, the two program counters and retirement.
Every register outside the execution footprint comes from the public image. For the
configured SP1 machine the event marker starts cleared and refreshing the interrupt
register leaves its initial value unchanged.
-/

namespace SP1Clean.FormalModel.BootClaim
open Semantics Machine Soundness.Target LeanRV64D

/-- The only register values the prover supplies for the final Sail state. -/
structure BootRegisters where
  /-- Integer registers in increasing order, skipping the architectural constant x0. -/
  gprs : Vector (BitVec 64) 31
  /-- Current program counter. -/
  pc : BitVec 64
  /-- Sail's saved successor, which may differ from PC after a host call. -/
  nextPC : BitVec 64
  /-- Retired instruction count. -/
  retired : BitVec 64
  /-- Last retirement decision. -/
  increment : Bool

namespace BootRegisters

private def index (i : Fin 31) := BitVec.ofNat 5 (i.val + 1)

/-- Project values without materializing the dense Sail memory. -/
def capture (t : SailSnapshot) : BootRegisters :=
  { gprs := Vector.ofFn fun i =>
      ((t.registers.get? (reg_idx_to_Register (index i))).map (cast (reg_idx_must_64 (index i)))).getD 0
    pc := (t.registers.get? .PC).getD 0
    nextPC := (t.registers.get? .nextPC).getD 0
    retired := (t.registers.get? .minstret).getD 0
    increment := (t.registers.get? .minstret_increment).getD false }

private abbrev Write := (r : Register) × RegisterType r

private def writes (o : BootRegisters) : List Write :=
  ⟨.PC, o.pc⟩ :: ⟨.nextPC, o.nextPC⟩ :: ⟨.minstret, o.retired⟩ :: ⟨.minstret_increment, o.increment⟩ ::
    List.ofFn fun i : Fin 31 => ⟨reg_idx_to_Register (index i), bitVecToRegidxVal (index i) o.gprs[i]⟩

/-- Update just the writable slots in the public boot register file. -/
def restore (o : BootRegisters) (c : BootClaim) : SailRegisterFile.Map :=
  (c.boot []).sail.registers.insertMany o.writes

private theorem insert_eq (src dst : SailRegisterFile.Map) (xs : List Write)
    (values : ∀ x ∈ xs, dst.get? x.1 = some x.2)
    (unchanged : ∀ r, r ∉ xs.map Sigma.fst → src.get? r = dst.get? r) :
    src.insertMany xs = dst := by
  induction xs generalizing src with
  | nil =>
    rw [Std.ExtDHashMap.insertMany_nil]
    exact Std.ExtDHashMap.ext_get? fun r => unchanged r (by simp)
  | cons x xs ih =>
    rw [Std.ExtDHashMap.insertMany_cons]
    apply ih _ (fun y h => values y (List.mem_cons_of_mem x h))
    intro r other
    by_cases same : x.1 = r
    · subst r
      exact Std.ExtDHashMap.get?_insert_self.trans (values x List.mem_cons_self).symm
    · rw [Std.ExtDHashMap.get?_insert, dite_eq_right (fun h => same (beq_iff_eq.mp h))]
      exact unchanged r (by simp [Ne.symm same, other])

private theorem cast_back {α : Type} (h : α = BitVec 64) (v : α) :
    (h ▸ ((some v).map (cast h)).getD 0 : α) = v := by
  cases h
  rfl

private theorem values (t : SailSnapshot) (init : t.skeleton.isInitialized) :
    ∀ x ∈ (capture t).writes, t.registers.get? x.1 = some x.2 := by
  have present (r : Register) : t.registers.get? r = some (t.registers.get r (init r)) :=
    Std.ExtDHashMap.get?_eq_some_get (init r)
  intro x h
  simp only [writes, List.mem_cons, List.mem_ofFn] at h
  rcases h with rfl | rfl | rfl | rfl | ⟨i, rfl⟩
  · simp only [capture, present, Option.getD_some]
  · simp only [capture, present, Option.getD_some]
  · simp only [capture, present, Option.getD_some]
  · simp only [capture, present, Option.getD_some]
  · simp only [capture, Vector.getElem_ofFn, Fin.getElem_fin, present, bitVecToRegidxVal]
    exact congrArg some (cast_back _ _).symm

private theorem gpr_present (o : BootRegisters) (i : BitVec 5) (nz : i ≠ 0) :
    reg_idx_to_Register i ∈ o.writes.map Sigma.fst := by
  have pos : 0 < i.toNat := Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
  let j : Fin 31 := ⟨i.toNat - 1, by have := i.isLt; omega⟩
  have idx : index j = i := by
    unfold index
    rw [show j.val + 1 = i.toNat by dsimp [j]; omega]
    simp
  refine List.mem_map.mpr ⟨⟨reg_idx_to_Register (index j), bitVecToRegidxVal (index j) o.gprs[j]⟩, ?_, ?_⟩
  · simp only [writes, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))))
  · exact congrArg reg_idx_to_Register idx

private theorem initial_marker (pc : BitVec 64) :
    (configuredState pc).regs.get? .written_event_index = some none := by
  rw [cfgState_get?_other pc _ (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem initial_mip (pc : BitVec 64) :
    some (TryStepReduction.refreshedMip (configuredState pc)) = (configuredState pc).regs.get? .mip := by
  have isa := Std.ExtDHashMap.get?_eq_some_get (cfgState_init pc .misa)
  rw [cfgState_misa] at isa
  rw [TryStepReduction.refreshedMip, isa,
    cfgState_get?_other pc .mip (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem restore_eq (boot t : SailSnapshot) (frame : boot.checkFrame t = true)
    (interrupts : t.registers.get? .mip = boot.registers.get? .mip)
    (marker : t.registers.get? .written_event_index = boot.registers.get? .written_event_index) :
    boot.registers.insertMany (capture t).writes = t.registers := by
  obtain ⟨init, fixed, _, _⟩ := (SailSnapshot.checkFrame_iff ..).mp frame
  apply insert_eq _ _ _ (values t init)
  intro r skipped
  by_cases mutable : SailSnapshot.executionRegister r = true
  · have absent := skipped
    simp only [writes, List.map_cons, List.mem_cons, not_or] at absent
    simp only [SailSnapshot.executionRegister, decide_eq_true_eq] at mutable
    rcases mutable with pc | next | retired | increment | rfl | rfl | ⟨i, nz, rfl⟩
    · exact (absent.1 pc).elim
    · exact (absent.2.1 next).elim
    · exact (absent.2.2.1 retired).elim
    · exact (absent.2.2.2.1 increment).elim
    · exact interrupts.symm
    · exact marker.symm
    · exact (skipped (gpr_present _ i nz)).elim
  · exact fixed r (Bool.eq_false_of_not_eq_true mutable)

private theorem refresh_congr (a b : SailState) (regs : a.regs = b.regs) :
    TryStepReduction.refreshedMip a = TryStepReduction.refreshedMip b := by
  rw [TryStepReduction.refreshedMip, TryStepReduction.refreshedMip, regs]

private theorem restore_configured (pc : BitVec 64) (boot t : ExecutionSnapshot) {events : List ExecutionEvent}
    (regs : boot.sail.registers = (configuredState pc).regs)
    (frame : boot.sail.checkFrame t.sail = true) (dynamic : Shard.DynamicMatch boot t events) :
    boot.sail.registers.insertMany (capture t.sail).writes = t.sail.registers ∧
    boot.sail.cycleCount = t.sail.cycleCount ∧ boot.sail.output = t.sail.output := by
  refine ⟨restore_eq _ _ frame ?_ ?_, ((SailSnapshot.checkFrame_iff ..).mp frame).2.2⟩
  · rw [dynamic.interrupts, refresh_congr boot.sail.realize (configuredState pc) regs,
      regs, initial_mip, ite_self]
  · rw [dynamic.eventIndex, regs, initial_marker, ite_self]

/-- The configured machine's dynamic effects, preserved register lookups, and
runtime state follow from the complete execution, including host-only paths. -/
theorem restore_frame (c : BootClaim) (t : ExecutionSnapshot) {hints : List Bytes} {events : List ExecutionEvent}
    (run : Shard.ReleaseStatementExecution c.limits SP1Prime c.commitments c.image (c.boot hints) t events) :
    (capture t.sail).restore c = t.sail.registers ∧
    (c.boot []).sail.cycleCount = t.sail.cycleCount ∧ (c.boot []).sail.output = t.sail.output := by
  have boot : (c.boot []).sail = (c.boot hints).sail := rfl
  rw [restore, boot]
  exact restore_configured c.image.entry (c.boot hints) t rfl run.1.1.1.checkFrame run.1.1.1.dynamicMatch

end BootRegisters
end SP1Clean.FormalModel.BootClaim
