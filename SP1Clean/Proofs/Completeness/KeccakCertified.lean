import SP1Clean.Proofs.Completeness.KeccakRows

/-! # Physical Keccak contracts at every chronological supervisor retirement -/

namespace SP1Clean.TraceGen.SparseTape.Supervisor
open Semantics Machine Soundness.Target ExecutionSnapshot Native.Keccak FormalModel.Shard LeanRV64D

/-- Obligations of a compiled precompile occurrence at its exact execution label. -/
def Row.KeccakValid (e : ExecutionEvent) : Row → Prop
  | .core _ => ∀ c, e = .syscall c → c.rawCode ≠ Semantics.Keccak.code
  | .keccak cpu controller rounds =>
    e = .syscall (Soundness.syscallEventOfRow cpu) ∧
    (∀ data hint, Syscall.hostCircuit.ProverAssumptions cpu data hint) ∧
    Controller.Assumptions controller ∧ Controller.Spec controller ∧
    (∀ i : Fin 24, Permute.Spec (rounds i)) ∧ Controller.RoundLedger {controller} ↑(List.ofFn rounds)

private theorem plan_bound (f : AccessFrontier) (base : ℕ) (plan : InstructionAccessPlan)
    (prior : f.BoundedAt (base + 4)) : (advancePlan f base plan).BoundedAt (base + 4) := by
  induction plan generalizing f with
  | nil => exact prior
  | cons touch rest ih =>
    apply ih
    intro loc
    by_cases eq : loc = touch.loc
    · subst loc
      rw [advanceFrontier_same]
      have := touch.slot.recordOffset_le_four
      unfold PlannedTouch.recordTime
      omega
    · rw [advanceFrontier_of_ne _ _ _ eq]
      exact prior loc

private theorem call_bound (f : AccessFrontier) (base : ℕ) (c : CoreSyscallEvent)
    (prior : f.BoundedAt (base - 1)) : (syscallFrontier f base c).BoundedAt (base + 263) ∧
      (afterCall f base c).BoundedAt (base + 263) := by
  have reg := (plan_bound f base (syscallRegisterPlan c) (prior.mono (by omega))).mono (show base + 4 ≤ base + 263 by omega)
  constructor <;> intro loc <;> cases loc with
  | reg i => exact reg (.reg i)
  | ram cell =>
    have h := prior (.ram cell)
    simp only [afterCall, syscallFrontier, AccessSlot.recordOffset_ram]
    split <;> omega

private theorem step_clock {host : HostPolicy} {program : GuestProgram} {s t : ExecutionState} {e : ExecutionEvent}
    (step : Semantics.Keccak.supervisorStep host program s e t) : t.clock = s.clock + e.duration := by
  cases e with
  | ordinary => exact ExecutionStep.clock step
  | syscall c =>
    by_cases k : c.rawCode = Semantics.Keccak.code
    · simp only [Semantics.Keccak.supervisorStep, k, ite_true] at step
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ := step
      rfl
    · simp only [Semantics.Keccak.supervisorStep, k, ite_false] at step
      exact ExecutionStep.clock step

private theorem row_at {host : HostPolicy} {program : GuestProgram} {s next : ExecutionSnapshot}
    {before out : AccessFrontier} {e : ExecutionEvent} {row : Row}
    (made : compileRow? program s next before e = some (row, out))
    (step : Semantics.Keccak.supervisorStep host program s.realize e next.realize)
    (encoded : eventEncodedAt program s.realize e)
    (ran : supervisorStep? host program s e = some next)
    (prior : before.BoundedAt (s.clock - 1)) (fits : s.clock < 2 ^ 48) :
    row.KeccakValid e ∧ out.BoundedAt (next.clock - 1) := by
  have clock : next.clock = s.clock + e.duration := step_clock step
  cases e with
  | ordinary =>
    simp only [compileRow?, SparseTape.compileRow?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at made
    obtain ⟨_, ⟨_, _, compiled, generated, rfl⟩, same⟩ := made
    cases same
    constructor
    · intro c impossible
      cases impossible
    · rw [compileInstructionEvent?_nextFrontier generated, clock]
      exact (plan_bound _ s.clock _ (prior.mono (by omega))).mono (show s.clock + 4 ≤ s.clock + 8 - 1 by omega)
  | syscall c =>
    by_cases k : c.rawCode = Semantics.Keccak.code
    · simp only [supervisorStep?, k, ite_true] at ran
      rw [ite_eq_left (show s.clock % 8 = 1 from encoded.1)] at ran
      obtain ⟨⟨next', label⟩, actual, equal⟩ := Option.bind_eq_some_iff.mp ran
      split at equal
      next same =>
        change label = c at same
        subst label
        cases Option.some.inj equal
        obtain ⟨pc, ptr, _, _, _, fetch, _, _, allowed, _, rfl⟩ := (Semantics.Keccak.step?_eq_some_iff ..).mp actual
        simp only [compileRow?, k, ite_true] at made
        cases made
        obtain ⟨decoded, cpu⟩ := physical_cpu before pc ptr s.clock allowed encoded.1 fits (Executes.fetched_bound fetch) (prior.mono (by omega))
        obtain ⟨ctrl, spec, rounds, paid⟩ := physical_call s.sail.memory before ptr.toNat s.clock
          (of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).1) encoded.1 fits prior
        exact ⟨⟨congrArg ExecutionEvent.syscall decoded.symm, cpu, ctrl, spec, rounds, paid⟩,
          clock ▸ (call_bound before s.clock _ prior).2⟩
      next => contradiction
    · simp only [compileRow?, k, ite_false, SparseTape.compileRow?, bind, Option.bind_some,
        pure, Option.some.injEq] at made
      cases made
      refine ⟨fun other same => ExecutionEvent.syscall.inj same ▸ k, ?_⟩
      rw [clock]
      exact (call_bound before s.clock _ prior).1

private theorem certified (image : ProgramImage) (valid : image.Valid) (decodable : image.Decodable)
    (p : ℕ) (source : ExecutionSnapshot) (before : AccessFrontier) (events : List ExecutionEvent) (tape : Tape)
    (built : compile? (policy p image) (image.toGuestProgram valid) source before events = some tape)
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail) :
    source.clock ≤ tape.final.clock ∧ (tape.final.clock < 2 ^ 48 → before.BoundedAt (source.clock - 1) →
      List.Forall₂ (fun e row => row.KeccakValid e) events tape.rows ∧ tape.frontier.BoundedAt (tape.final.clock - 1)) := by
  induction events generalizing source before tape with
  | nil =>
    cases Option.some.inj built
    exact ⟨le_rfl, fun _ prior => ⟨.nil, prior⟩⟩
  | cons e rest ih =>
    obtain ⟨next, first, ran⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨row, after⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨suffix, produced, same⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj same
    obtain ⟨step, encoded⟩ := (supervisor_one_iff valid decodable (host := policy p image) rfl cfg loaded e).mp
      ⟨next, first, rfl⟩
    have frame := supervisor_frame step cfg loaded
    obtain ⟨mono, tail⟩ := ih next after suffix produced frame.1 (image.romLoaded_of_readOnly valid frame.2 loaded)
    have clock : next.clock = source.clock + e.duration := step_clock step
    have le : source.clock ≤ suffix.final.clock := by omega
    refine ⟨le, fun fit prior => ?_⟩
    obtain ⟨head, bounded⟩ := row_at made step encoded first prior (lt_of_le_of_lt le fit)
    obtain ⟨later, last⟩ := tail fit bounded
    exact ⟨.cons head later, last⟩

/-- Every Keccak occurrence in a compiled bounded mixed tape has a valid physical CPU, controller
and 24 balanced rounds. The strict incoming access times follow from the whole tape. -/
theorem compile_keccak_valid (p : ℕ) (image : ProgramImage) (source : ExecutionSnapshot) (events : List ExecutionEvent)
    (initial : ExecutionSourceValid image source) {tape : Tape}
    (built : compile? (policy p image) image.program source AccessFrontier.initial events = some tape)
    (bounded : tape.final.clock < 2 ^ 48) :
    List.Forall₂ (fun e row => row.KeccakValid e) events tape.rows ∧ tape.frontier.BoundedAt (tape.final.clock - 1) := by
  rw [image.program_eq initial.1.1] at built
  exact (certified image initial.1.1 initial.1.2.1 p source _ events tape built initial.configured initial.romLoaded).2
    bounded (fun _ => Nat.zero_lt_succ _)

end SP1Clean.TraceGen.SparseTape.Supervisor
