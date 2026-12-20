module

public import SP1Clean.FormalModel.BootClaim
import SP1Clean.FormalModel.ShardHeader

/-! # Writable Sail registers at a boot endpoint

The supplied words cover x1 through x31, the two program counters and retirement.
Every register outside the execution footprint comes from the public image. For the
configured SP1 machine the event marker starts cleared and refreshing the interrupt
register leaves its initial value unchanged.
-/

public section

namespace SP1Clean.FormalModel.BootClaim
open Semantics Machine LeanRV64D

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

private theorem index_ne_zero (i : Fin 31) : index i ≠ 0 := by
  have val : (index i).toNat = i.val + 1 := Nat.mod_eq_of_lt (by omega)
  intro eq
  rw [eq] at val
  change 0 = i.val + 1 at val
  omega

/-- The 31 mutable integer words of a native snapshot, in Sail register order. -/
@[expose] def writable (m : MemorySnapshot) : Vector (BitVec 64) 31 :=
  Vector.ofFn fun i => m.registers[i.val + 1]

/-- Project values without materializing the dense Sail memory. -/
@[expose] def capture (t : SailSnapshot) : BootRegisters :=
  { gprs := writable t.memorySnapshot
    pc := (t.registers.get? .PC).getD 0
    nextPC := (t.registers.get? .nextPC).getD 0
    retired := (t.registers.get? .minstret).getD 0
    increment := (t.registers.get? .minstret_increment).getD false }

private abbrev Write := (r : Register) × RegisterType r

private def integer (o : BootRegisters) (i : Fin 31) : Write :=
  ⟨reg_idx_to_Register (index i), bitVecToRegidxVal (index i) o.gprs[i]⟩

private def writes (o : BootRegisters) : List Write :=
  ⟨.PC, o.pc⟩ :: ⟨.nextPC, o.nextPC⟩ :: ⟨.minstret, o.retired⟩ :: ⟨.minstret_increment, o.increment⟩ ::
    List.ofFn o.integer

/-- Update just the writable slots in the public boot register file. -/
def restore (o : BootRegisters) (c : BootClaim) : SailRegisterFile.Map :=
  (c.boot []).sail.registers.insertMany o.writes

/-- Restoring writable registers preserves the domain of the boot register map. -/
theorem mem_restore (o : BootRegisters) (c : BootClaim) {r : Register}
    (mem : r ∈ (c.boot []).sail.registers) : r ∈ o.restore c := by
  rw [restore]
  exact Std.ExtDHashMap.mem_insertMany_of_mem mem

/-- Restoring the integer-register bank leaves each control update in force. -/
theorem read_control (o : BootRegisters) (c : BootClaim) (r : Register)
    (other : ∀ i : BitVec 5, r ≠ reg_idx_to_Register i) :
    (o.restore c).get? r =
      (((((c.boot []).sail.registers.insert .PC o.pc).insert .nextPC o.nextPC).insert
        .minstret o.retired).insert .minstret_increment o.increment).get? r := by
  have absent : ((List.ofFn o.integer).map Sigma.fst).contains r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    obtain ⟨entry, member, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact other (index i) eq.symm
  rw [restore, writes, Std.ExtDHashMap.insertMany_cons, Std.ExtDHashMap.insertMany_cons,
    Std.ExtDHashMap.insertMany_cons, Std.ExtDHashMap.insertMany_cons]
  exact Std.ExtDHashMap.get?_insertMany_list_of_contains_eq_false absent

/-- Restoring arbitrary integer advice cannot overwrite the control register. -/
theorem pc_restore (o : BootRegisters) (c : BootClaim) :
    (o.restore c).get? .PC = some o.pc := by
  rw [read_control o c .PC (fun i => (PC_ne_reg_idx_toRegister i).mp)]
  rw [Std.ExtDHashMap.get?_insert, dite_eq_right (by decide),
    Std.ExtDHashMap.get?_insert, dite_eq_right (by decide),
    Std.ExtDHashMap.get?_insert, dite_eq_right (by decide), Std.ExtDHashMap.get?_insert_self]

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
    (h ▸ (h ▸ some v : Option (BitVec 64)).getD 0 : α) = v := by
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
  · simp only [integer, capture, writable, Vector.getElem_ofFn, Fin.getElem_fin,
      SailSnapshot.memorySnapshot]
    change t.registers.get? (reg_idx_to_Register (index i)) =
      some (bitVecToRegidxVal (index i) ((t.skeleton.get_reg? (index i)).getD 0))
    rw [SailState.get_reg?, ite_eq_right (index_ne_zero i)]
    simp only [SailSnapshot.skeleton, present, bitVecToRegidxVal]
    exact congrArg some (cast_back _ _).symm

private theorem gpr_present (o : BootRegisters) (i : BitVec 5) (nz : i ≠ 0) :
    reg_idx_to_Register i ∈ o.writes.map Sigma.fst := by
  have pos : 0 < i.toNat := Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
  let j : Fin 31 := ⟨i.toNat - 1, by have := i.isLt; omega⟩
  have idx : index j = i := by
    unfold index
    rw [show j.val + 1 = i.toNat by dsimp [j]; omega]
    simp
  refine List.mem_map.mpr ⟨o.integer j, ?_, ?_⟩
  · simp only [writes, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))))
  · exact congrArg reg_idx_to_Register idx

private theorem distinct (o : BootRegisters) :
    (List.ofFn o.integer).Pairwise (fun a b => (a.1 == b.1) = false) := by
  apply List.pairwise_ofFn.mpr
  intro i j lt
  apply beq_eq_false_iff_ne.mpr
  change reg_idx_to_Register (index i) ≠ reg_idx_to_Register (index j)
  rw [ne_eq, regidxToRegister_inj]
  have val (k : Fin 31) : (index k).toNat = k.val + 1 := Nat.mod_eq_of_lt (by omega)
  rintro (eq | ⟨zero, _⟩ | ⟨_, zero⟩)
  · have same := congrArg BitVec.toNat eq
    rw [val, val] at same
    omega
  · exact index_ne_zero i zero
  · exact index_ne_zero j zero

private theorem get_integer (o : BootRegisters) (c : BootClaim) (i : Fin 31) :
    (o.restore c).get? (reg_idx_to_Register (index i)) = some (bitVecToRegidxVal (index i) o.gprs[i]) := by
  have get (m : SailRegisterFile.Map) :
      (m.insertMany (List.ofFn o.integer)).get? (o.integer i).1 = some (o.integer i).2 :=
    Std.ExtDHashMap.get?_insertMany_list_of_mem (k := (o.integer i).1) (v := (o.integer i).2)
      (beq_self_eq_true _) (distinct o) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [restore, writes, Std.ExtDHashMap.insertMany_cons, Std.ExtDHashMap.insertMany_cons,
    Std.ExtDHashMap.insertMany_cons, Std.ExtDHashMap.insertMany_cons]
  exact get _

private theorem read_back {α : Type} (h : α = BitVec 64) (v : BitVec 64) :
    (h ▸ some (h ▸ v : α) : Option (BitVec 64)) = some v := by
  cases h
  rfl

/-- Reading back the writable GPRs recovers all 31 supplied words, even on an
arbitrary submitted endpoint with no execution or initialization premise. -/
theorem writable_restore (o : BootRegisters) (c : BootClaim) (s : SailSnapshot)
    (regs : s.registers = o.restore c) : writable s.memorySnapshot = o.gprs := by
  apply Vector.ext
  intro i hi
  let j : Fin 31 := ⟨i, hi⟩
  simp only [writable, Vector.getElem_ofFn, SailSnapshot.memorySnapshot]
  change (s.skeleton.get_reg? (index j)).getD 0 = o.gprs[j]
  rw [SailState.get_reg?, ite_eq_right (index_ne_zero j)]
  simp only [SailSnapshot.skeleton, regs, get_integer, bitVecToRegidxVal, read_back, Option.getD_some]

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
