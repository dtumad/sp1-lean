module

import ToClean.PolyFun.Trace
public import SP1Clean.Proofs.Completeness.SparseTape
public import SP1Clean.Semantics.Execution.SupervisorMachine
public import SP1Clean.Semantics.Execution.KeccakReplay
import SP1Clean.Semantics.Execution.ExecutionFrame

/-! # Exact finite replay of encoded supervisor traces with Keccak -/

public section

namespace SP1Clean.TraceGen.SparseTape
open Semantics Machine LeanRV64D Advance FormalModel.Shard ExecutionSnapshot

private theorem call_iff {policy : HostPolicy} {program : GuestProgram} {source final : ExecutionSnapshot}
    {call : CoreSyscallEvent} (raw : call.rawCode = Keccak.code) :
    supervisorStep? policy program source (.syscall call) = some final ↔
      source.clock % 8 = 1 ∧ Keccak.step? source policy program = some (final, call) := by
  by_cases phase : source.clock % 8 = 1
  · cases ran : Keccak.step? source policy program with
    | none => simp [supervisorStep?, phase, raw, ran]
    | some pair =>
      obtain ⟨next, label⟩ := pair
      by_cases same : label = call <;> simp [supervisorStep?, phase, raw, ran, same]
  · simp [supervisorStep?, raw, phase]

/-- The finite supervisor retires precisely the encoded single-step transitions. -/
theorem supervisor_one_iff {image : ProgramImage} (valid : image.Valid) (decodable : image.Decodable)
    {host : HostPolicy} (upper : host.memory.upper = 2 ^ 48) {s : ExecutionSnapshot} {t : ExecutionState}
    (cfg : SailConfigured s.realize.sail) (loaded : RomLoaded (image.toGuestProgram valid) s.realize.sail)
    (label : ExecutionEvent) :
    (∃ out, supervisorStep? host (image.toGuestProgram valid) s label = some out ∧ out.realize = t) ↔
      Keccak.supervisorStep host (image.toGuestProgram valid) s.realize label t ∧
      eventEncodedAt (image.toGuestProgram valid) s.realize label := by
  let program := image.toGuestProgram valid
  have old (e : ExecutionEvent) :
      (∃ out, nativeStep? host program s e = some out ∧ out.realize = t) ↔
      ExecutionStep host program s.realize e t ∧ eventEncodedAt program s.realize e := by
    constructor
    · rintro ⟨out, ran, rfl⟩
      exact nativeStep?_sound upper cfg loaded ran
    · rintro ⟨step, encoded⟩
      exact nativeStep?_complete decodable upper cfg loaded step encoded
  cases label with
  | ordinary => exact old .ordinary
  | syscall call =>
    by_cases raw : call.rawCode = Keccak.code
    · change _ ↔ (if call.rawCode = Keccak.code then Keccak.Step host program s.realize call t else _) ∧ _
      rw [ite_eq_left raw, Keccak.step_iff]
      constructor
      · rintro ⟨out, run, same⟩
        obtain ⟨phase, ran⟩ := (call_iff raw).mp run
        exact ⟨⟨out, ran, same⟩, phase, nofun⟩
      · rintro ⟨⟨out, ran, same⟩, encoded⟩
        exact ⟨out, (call_iff raw).mpr ⟨encoded.1, ran⟩, same⟩
    · simpa only [Keccak.supervisorStep, supervisorStep?, raw, ↓reduceIte] using old (.syscall call)

attribute [local irreducible] Keccak.permute Keccak.bytes

/-- Every supervisor step preserves the Sail configuration and read-only bytes. -/
theorem supervisor_frame {host : HostPolicy} {program : GuestProgram} {label : ExecutionEvent}
    {s t : ExecutionState} (step : Keccak.supervisorStep host program s label t)
    (cfg : SailConfigured s.sail) (loaded : RomLoaded program s.sail) :
    SailConfigured t.sail ∧ ∀ addr, host.memory.readOnly addr = true → t.sail.mem.get? addr = s.sail.mem.get? addr := by
  cases label with
  | ordinary => exact ExecutionStep.frame step cfg loaded
  | syscall call =>
    by_cases raw : call.rawCode = Keccak.code
    · simp only [Keccak.supervisorStep, raw, ite_true] at step
      obtain ⟨pc, ptr, _, _, _, _, _, _, ok, rfl, _⟩ := step
      constructor
      · apply Advance.SailConfigured.congr cfg
        · exact SailState.isInitialized_insert { s.sail with regs := s.sail.regs.insert Register.x5 Keccak.code }
            (SailState.isInitialized_insert s.sail cfg.init Register.x5 Keccak.code) Register.PC (pc + 4)
        · intro reg member
          have pcOther : ¬ ((Register.PC == reg) = true) := by
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have x5Other : ¬ ((Register.x5 == reg) = true) := by
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          change ((s.sail.regs.insert Register.x5 Keccak.code).insert Register.PC (pc + 4)).get? reg = _
          rw [Std.ExtDHashMap.get?_insert, dite_eq_right pcOther, Std.ExtDHashMap.get?_insert, dite_eq_right x5Other]
      · let write : HostMemoryWrite := ⟨ptr.toNat, (Keccak.bytes (Keccak.permute (Keccak.sailInput s.sail ptr.toNat))).toList⟩
        have len : write.bytes.length = 200 := by simp only [write, Vector.length_toList]
        exact write.preserves_readOnly s.sail.mem host.memory (by rw [len]; exact (Bool.and_eq_true_iff.mp ok).2)
    · simp only [Keccak.supervisorStep, raw, ite_false] at step
      exact ExecutionStep.frame step cfg loaded

private theorem replay_iff_supervisor (p : ℕ) (image : ProgramImage) (valid : image.Valid)
    (decodable : image.Decodable) (source : ExecutionSnapshot) (target : ExecutionState)
    (events : List ExecutionEvent) (cfg : SailConfigured source.realize.sail)
    (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail) :
    (∃ final, replaySupervisor? (policy p image) (image.toGuestProgram valid) source events = some final ∧
      final.realize = target) ↔ (Keccak.machine (policy p image) (image.toGuestProgram valid)).Trace source.realize events target := by
  let host := policy p image
  let program := image.toGuestProgram valid
  induction events generalizing source with
  | nil =>
    simp [replaySupervisor?]
    exact (PFunctor.DynSystem.Labeled.Trace.nil_iff (m := Keccak.machine host program)
      (s := source.realize) (t := target)).symm
  | cons label rest ih =>
    refine Iff.trans ?_ (Keccak.trace_cons_iff host program source.realize target label rest).symm
    have atNext {mid : ExecutionSnapshot} (step : Keccak.supervisorStep host program source.realize label mid.realize) :=
      let frame := supervisor_frame step cfg loaded
      ih mid frame.1 (image.romLoaded_of_readOnly valid frame.2 loaded)
    constructor
    · rintro ⟨out, ran, rfl⟩
      obtain ⟨mid, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨step, encoded⟩ := (supervisor_one_iff valid decodable rfl cfg loaded label).mp ⟨mid, first, rfl⟩
      exact ⟨mid.realize, step, encoded, (atNext step).mp ⟨out, tail, rfl⟩⟩
    · rintro ⟨mid, step, encoded, suffix⟩
      obtain ⟨middle, first, rfl⟩ := (supervisor_one_iff valid decodable rfl cfg loaded label).mpr ⟨step, encoded⟩
      obtain ⟨out, tail, last⟩ := (atNext step).mpr suffix
      exact ⟨out, Option.bind_eq_some_iff.mpr ⟨middle, first, tail⟩, last⟩

/-- Complete mixed supervisor replay realizes the PolyFun trace at the exact Sail, host and clock endpoint. -/
theorem replay_withKeccak_iff (p : ℕ) (image : ProgramImage) (source : ExecutionSnapshot)
    (target : ExecutionState) (events : List ExecutionEvent) (initial : ExecutionSourceValid image source) :
    (∃ final, replaySupervisor? (policy p image) image.program source events = some final ∧
      final.realize = target) ↔ (Keccak.machine (policy p image) image.program).Trace source.realize events target := by
  rw [image.program_eq initial.1.1]
  exact replay_iff_supervisor p image initial.1.1 initial.1.2.1 source target events initial.configured initial.romLoaded

end SP1Clean.TraceGen.SparseTape
