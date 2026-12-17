module

public import SP1Clean.Export.BootExecution
public import SP1Clean.FormalModel.BootEditFrame
public import SP1Clean.FormalModel.Contracts.SailBoundary

/-! # Retirement observations at a boot endpoint

The boot image fixes the retirement controls. The opening restores only the
writable register values. Consequently the terminal mode and the high bits
of the saved PC can be checked directly on the opening. A successful HALT
advances the execution clock even when there are no ordinary instructions.
-/

public section

namespace SP1Clean.Export.BootRetirement
open Semantics Machine FormalModel BootClaim LeanRV64D OrdinaryObservation

-- Separate the four control writes from the final integer-register batch.
-- This keeps the proof independent of the size of the configured register map.
private theorem read_control (o : BootRegisters) (c : BootClaim) (r : Register)
    (other : ∀ i : BitVec 5, r ≠ reg_idx_to_Register i) :
    (o.restore c).get? r =
      (((((c.boot []).sail.registers.insert .PC o.pc).insert .nextPC o.nextPC).insert
        .minstret o.retired).insert .minstret_increment o.increment).get? r := by
  let gprs : List ((k : Register) × RegisterType k) := List.ofFn fun i : Fin 31 =>
    let j := BitVec.ofNat 5 (i.val + 1)
    ⟨reg_idx_to_Register j, bitVecToRegidxVal j o.gprs[i]⟩
  have absent : (gprs.map Sigma.fst).contains r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    obtain ⟨entry, member, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact other (BitVec.ofNat 5 (i.val + 1)) eq.symm
  let updates : List ((k : Register) × RegisterType k) :=
    ⟨.PC, o.pc⟩ :: ⟨.nextPC, o.nextPC⟩ :: ⟨.minstret, o.retired⟩ :: ⟨.minstret_increment, o.increment⟩ :: gprs
  change ((c.boot []).sail.registers.insertMany updates).get? r = _
  unfold updates
  rw [Std.ExtDHashMap.insertMany_cons, Std.ExtDHashMap.insertMany_cons,
    Std.ExtDHashMap.insertMany_cons, Std.ExtDHashMap.insertMany_cons]
  exact Std.ExtDHashMap.get?_insertMany_list_of_contains_eq_false absent

private theorem preserved (o : BootRegisters) (c : BootClaim) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (counter : r ≠ .minstret)
    (flag : r ≠ .minstret_increment) (other : ∀ i : BitVec 5, r ≠ reg_idx_to_Register i) :
    (o.restore c).get? r = (c.boot []).sail.registers.get? r := by
  rw [read_control o c r other,
    Std.ExtDHashMap.get?_insert, dite_eq_right (fun h => flag (beq_iff_eq.mp h).symm),
    Std.ExtDHashMap.get?_insert, dite_eq_right (fun h => counter (beq_iff_eq.mp h).symm),
    Std.ExtDHashMap.get?_insert, dite_eq_right (fun h => next (beq_iff_eq.mp h).symm),
    Std.ExtDHashMap.get?_insert, dite_eq_right (fun h => pc (beq_iff_eq.mp h).symm)]

private theorem separate (r : Register)
    (member : r ∈ [Register.nextPC, .minstret, .minstret_increment, .mip, .written_event_index]) :
    ∀ i : BitVec 5, r ≠ reg_idx_to_Register i := by
  rintro i rfl
  revert member
  unfold reg_idx_to_Register
  split <;> decide

private theorem controls (o : BootRegisters) (c : BootClaim) :
    (o.restore c).get? .minstret_increment = some o.increment ∧
    (o.restore c).get? .nextPC = some o.nextPC ∧
    (o.restore c).get? .minstret = some o.retired ∧
    (o.restore c).get? .mip = (c.boot []).sail.registers.get? .mip ∧
    (o.restore c).get? .written_event_index = (c.boot []).sail.registers.get? .written_event_index := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [read_control o c .minstret_increment (separate .minstret_increment (by decide)),
      Std.ExtDHashMap.get?_insert_self]
  · rw [read_control o c .nextPC (separate .nextPC (by decide)),
      Std.ExtDHashMap.get?_insert, dite_eq_right (by decide),
      Std.ExtDHashMap.get?_insert, dite_eq_right (by decide), Std.ExtDHashMap.get?_insert_self]
  · rw [read_control o c .minstret (separate .minstret (by decide)),
      Std.ExtDHashMap.get?_insert, dite_eq_right (by decide), Std.ExtDHashMap.get?_insert_self]
  · exact preserved o c .mip (by decide) (by decide) (by decide) (by decide) (separate .mip (by decide))
  · exact preserved o c .written_event_index (by decide) (by decide) (by decide) (by decide)
      (separate .written_event_index (by decide))

variable {c : BootClaim} (hs : List Bytes) (d : EndpointData c) (pc : BitVec 64)
  (clock : Nat) (es : List (MemLoc × BitVec 64))

/-- Boot starts with both the instruction-counter inhibit and the machine filter cleared. -/
theorem boot_enabled (c : BootClaim) (hs : List Bytes) :
    retirementEnabled (c.boot hs).sail.skeleton = true := by
  rw [retirementEnabled, show (c.boot hs).sail.skeleton.regs = (configuredState c.image.entry).regs from rfl,
    cfgState_get?_other _ .mcountinhibit (by decide) (by decide) (by decide) (by decide),
    cfgState_get?_other _ .minstretcfg (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem interrupts (c : BootClaim) (hs : List Bytes) :
    (c.boot []).sail.registers.get? .mip = some (TryStepReduction.refreshedMip (c.boot hs).sail.skeleton) := by
  have isa := Std.ExtDHashMap.get?_eq_some_get (cfgState_init c.image.entry .misa)
  rw [cfgState_misa] at isa
  change (configuredState c.image.entry).regs.get? .mip = _
  rw [TryStepReduction.refreshedMip,
    show (c.boot hs).sail.skeleton.regs = (configuredState c.image.entry).regs from rfl, isa,
    cfgState_get?_other _ .mip (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- Every opening preserves the initialized machine frame, including the runtime fields. -/
theorem boot_frame :
    (c.boot hs).sail.checkFrame ((d.opening pc clock es).snapshot c).sail = true := by
  apply (SailSnapshot.checkFrame_iff ..).mpr
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro r
    change r ∈ (d.opening pc clock es).registers.restore c
    rw [BootRegisters.restore]
    apply Std.ExtDHashMap.mem_insertMany_of_mem
    exact cfgState_init c.image.entry r
  · intro r fixed
    obtain ⟨a, b, f, g, _, _, h⟩ := SailSnapshot.fixed_register fixed
    exact (preserved (d.opening pc clock es).registers c r a b f g h).symm

/-- A host-only path keeps both the initial flag and the complete saved PC. -/
theorem boot_quiet :
    quiet (c.boot hs).sail ((d.opening pc clock es).snapshot c).sail = true ↔
      d.increment = false ∧ d.nextPC = 0 := by
  let o := (d.opening pc clock es).registers
  obtain ⟨flag, next, _, mip, marker⟩ := controls o c
  rw [quiet_iff, show ((d.opening pc clock es).snapshot c).sail.registers = o.restore c from rfl,
    flag, next, mip, marker, show (c.boot hs).sail.registers = (configuredState c.image.entry).regs from rfl,
    cfgState_get?_other _ .minstret_increment (by decide) (by decide) (by decide) (by decide),
    cfgState_get?_other _ .nextPC (by decide) (by decide) (by decide) (by decide)]
  constructor
  · exact fun h => ⟨Option.some.inj h.1, Option.some.inj h.2.2.2⟩
  · rintro ⟨inc, saved⟩
    exact ⟨congrArg some inc, rfl, rfl, congrArg some saved⟩

/-- A path with an ordinary retirement sets the flag and saves a 48-bit successor. -/
theorem boot_refreshed :
    refreshed (c.boot hs).sail ((d.opening pc clock es).snapshot c).sail = true ↔
      d.increment = true ∧ d.nextPC.toNat < 2^48 := by
  let o := (d.opening pc clock es).registers
  obtain ⟨flag, next, _, mip, marker⟩ := controls o c
  rw [refreshed_iff, show ((d.opening pc clock es).snapshot c).sail.registers = o.restore c from rfl,
    flag, next, mip, marker, boot_enabled, interrupts c hs,
    show (c.boot []).sail.registers = (configuredState c.image.entry).regs from rfl,
    cfgState_get?_other _ .written_event_index (by decide) (by decide) (by decide) (by decide)]
  constructor
  · rintro ⟨inc, _, _, saved, eq, fit⟩
    have same : d.nextPC = saved := Option.some.inj eq
    exact ⟨Option.some.inj inc, same.symm ▸ fit⟩
  · rintro ⟨inc, fit⟩
    exact ⟨congrArg some inc, rfl, rfl, d.nextPC, rfl, fit⟩

/-- Once the clock has advanced, the boot frame and the two possible retirement
checks need just two public bounds and the saved-PC conditions on the opening. -/
theorem boot_static (advanced : 1 < clock) :
    SailBoundary.checkStatic (c.boot hs) ((d.opening pc clock es).snapshot c) = true ↔
      clock < 2^48 ∧ pc.toNat < 2^48 ∧ d.nextPC.toNat < 2^48 ∧ (d.increment = false → d.nextPC = 0) := by
  have different : (c.boot hs).clock ≠ ((d.opening pc clock es).snapshot c).clock := Nat.ne_of_lt advanced
  have current : ((d.opening pc clock es).snapshot c).pc = pc := by
    change (((d.opening pc clock es).registers.restore c).get? .PC).getD 0 = _
    rw [BootRegisters.pc_restore]
    rfl
  rw [SailBoundary.checkStatic, boot_frame, current, SailBoundary.checkRetirement, ite_eq_right different]
  simp only [Bool.and_eq_true, true_and, decide_eq_true_eq, Bool.or_eq_true, boot_quiet, boot_refreshed]
  constructor
  · rintro ⟨⟨time, address⟩, h⟩
    rcases h with ⟨_, saved⟩ | ⟨inc, fit⟩
    · exact ⟨time, address, by rw [saved]; decide, fun _ => saved⟩
    · exact ⟨time, address, fit, fun off => Bool.noConfusion (off.symm.trans inc)⟩
  · rintro ⟨time, address, fit, saved⟩
    refine ⟨⟨time, address⟩, ?_⟩
    cases h : d.increment with
    | false => exact Or.inl ⟨rfl, saved h⟩
    | true => exact Or.inr ⟨rfl, fit⟩

/-- The ambiguity mode cannot occur at boot. The endpoint flag selects the sentinel. -/
theorem boot_mode (saved : d.increment = false → d.nextPC = 0) :
    Mode.of (c.boot hs).sail ((d.opening pc clock es).snapshot c).sail =
      if d.increment then .nonempty else .empty := by
  unfold Mode.of
  cases flag : d.increment with
  | false =>
    have first := (boot_quiet hs d pc clock es).mpr ⟨flag, saved flag⟩
    have no : refreshed (c.boot hs).sail ((d.opening pc clock es).snapshot c).sail = false :=
      Bool.eq_false_of_not_eq_true fun h =>
        Bool.noConfusion (flag.symm.trans ((boot_refreshed hs d pc clock es).mp h).1)
    simp [first, no]
  | true =>
    have no : quiet (c.boot hs).sail ((d.opening pc clock es).snapshot c).sail = false :=
      Bool.eq_false_of_not_eq_true fun h =>
        Bool.noConfusion (((boot_quiet hs d pc clock es).mp h).1.symm.trans flag)
    simp [no]

/-- The verifier's terminal pull uses the submitted counter, saved PC and the boot flag. -/
theorem boot_finalFor {p : Nat} [Fact p.Prime] (saved : d.increment = false → d.nextPC = 0) :
    finalFor (p := p) (c.boot hs).sail ((d.opening pc clock es).snapshot c).sail =
      final (if d.increment then .nonempty else .empty) (bitVecToWord d.retired) (pcLimbs d.nextPC) 1 := by
  let o := (d.opening pc clock es).registers
  obtain ⟨_, next, counter, _, _⟩ := controls o c
  rw [finalFor, boot_mode hs d pc clock es saved,
    show ((d.opening pc clock es).snapshot c).sail.registers = o.restore c from rfl,
    next, counter, flagFor, boot_enabled]
  rfl

attribute [local irreducible] NativeShard.SpatialReads.Payload.assembly

/-- Arbitrary accepted rows have a nonempty path. Even a single HALT changes
the host exit status and consumes a positive amount of execution time. -/
theorem clock_of_checkRows {c : BootClaim} {hs : List Bytes} {t : ExecutionSnapshot}
    {rows : Air.Flat.EnsembleWitness (NativeShard.SpatialReads.Payload.assembly (BootExecution.context c hs t))}
    (ok : BootExecution.checkRows c hs t rows = true) : 1 < t.clock := by
  obtain ⟨events, checked⟩ := (BootExecution.checkRows_iff ..).mp ok
  obtain ⟨run, observed⟩ := (BootExecution.Witness.mk hs events t rows).execution_of_check checked
  have path : ExecutionPath (Shard.policy SP1Prime c.image) c.image.program
      (c.boot hs).realize events t.realize := run.1.1.1.2
  have positive : 0 < events.length := by
    apply List.length_pos_iff.mpr
    intro empty
    rw [empty] at path
    have running : t.host.exitCode = none :=
      congrArg (fun s : ExecutionState => s.host.exitCode) (ExecutionPath.nil_iff.mp path)
    have halted : t.host.exitCode.isSome = true := BootClaim.observes_halted observed
    rw [running] at halted
    exact Bool.noConfusion (show false = true from halted)
  have time : t.clock = 1 + (events.map ExecutionEvent.duration).sum := path.clock
  rw [time]
  exact Nat.lt_add_of_pos_right ((Nat.mul_pos (by decide : 0 < 8) positive).trans_le
    (event_count_le_ticks events))

end SP1Clean.Export.BootRetirement
