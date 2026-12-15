module

public import SP1Clean.Semantics.Execution.SparseTape

/-! # Discovering a bounded native execution from the guest's own instructions

One step obtains its label from the sparse host or ordinary interpreter. The runner
returns the exact replay tape and halting state, including a halt on the last fuel unit.
-/

@[expose] public section

namespace SP1Clean.Semantics

/-- Execute canonical boot using sparse memory throughout. -/
def ProgramImage.sparseBoot (image : ProgramImage) (input : HostInputs) : ExecutionSnapshot :=
  ⟨SailSnapshot.capture (Soundness.Target.configuredState image.entry) image.initialMemory, input.initialHost, 1⟩

theorem ProgramImage.executionBootSnapshot_eq_sparseBoot :
    ProgramImage.executionBootSnapshot = ProgramImage.sparseBoot := by
  funext image input
  simp only [ProgramImage.executionBootSnapshot, ProgramImage.sparseBoot, ExecutionSnapshot.capture,
    ProgramImage.executionBoot, ProgramImage.initialSailState, SailSnapshot.capture]

namespace ExecutionSnapshot

open Machine Soundness.Target LeanRV64D

variable (policy : HostPolicy) (program : GuestProgram)

/-- Execute a single step and obtain its event without a supplied trace. -/
def nextEvent? (s : ExecutionSnapshot) : Option (ExecutionEvent × ExecutionSnapshot) :=
  if s.clock % 8 = 1 then
    match s.hostStep? policy program with
    | some (t, call) => some (.syscall call, t)
    | none => (ordinaryStep? policy program s).map fun t => (.ordinary, t)
  else none

private theorem ordinary_none_of_host {s t : ExecutionSnapshot} {call : CoreSyscallEvent}
    (host : s.hostStep? policy program = some (t, call)) :
    ordinaryStep? policy program s = none := by
  unfold hostStep? at host
  cases pc : s.sail.registers.get? Register.PC with
  | none => simp [pc] at host
  | some addr =>
    simp only [pc, bind, Option.bind_some] at host
    split at host
    next fetched =>
      cases InstructionDecode.decode ECALL_ENC <;> simp_all [ordinaryStep?]
    next => contradiction

/-- Synthesizing a label and checking a supplied label describe the same single step. -/
theorem nextEvent?_eq_some_iff (s t : ExecutionSnapshot) (e : ExecutionEvent) :
    nextEvent? policy program s = some (e, t) ↔ s.nativeStep? policy program e = some t := by
  unfold nextEvent? nativeStep?
  split
  · cases host : s.hostStep? policy program with
    | none => cases e <;> simp
    | some pair =>
      obtain ⟨s', call⟩ := pair
      cases e with
      | ordinary => simp [ordinary_none_of_host policy program host]
      | syscall other => by_cases eq : call = other <;> simp [eq]
  · simp

private theorem nextEvent?_of_stopped {s : ExecutionSnapshot} (h : s.host.exitCode.isSome) :
    nextEvent? policy program s = none := by
  have host : s.hostStep? policy program = none := by
    unfold hostStep?
    cases s.sail.registers.get? Register.PC <;> simp [HostState.run, h]
  simp [nextEvent?, host, ordinaryStep?, h]

/-- Run until the first halt or exhaust the inclusive event budget. -/
def runToHalt? (s : ExecutionSnapshot) : Nat → Option (List ExecutionEvent × ExecutionSnapshot)
  | 0 => if s.host.exitCode.isSome then some ([], s) else none
  | fuel + 1 =>
    if s.host.exitCode.isSome then some ([], s) else do
      let (event, next) ← nextEvent? policy program s
      let (events, last) ← runToHalt? next fuel
      return (event :: events, last)

/-- Exact agreement with supplied-tape replay at any fuel, including zero. -/
theorem runToHalt?_eq_some_iff (fuel : Nat) (s t : ExecutionSnapshot) (events : List ExecutionEvent) :
    runToHalt? policy program s fuel = some (events, t) ↔
      events.length ≤ fuel ∧ t.host.exitCode.isSome ∧ s.replayNative? policy program events = some t := by
  induction fuel generalizing s events with
  | zero =>
    cases events with
    | nil => by_cases same : s = t <;> by_cases h : s.host.exitCode.isSome <;> simp_all [runToHalt?, replayNative?]
    | cons => simp [runToHalt?]
  | succ fuel ih =>
    cases events with
    | nil =>
      by_cases h : s.host.exitCode.isSome
      · simp [runToHalt?, replayNative?, h]
        rintro rfl
        exact h
      · simp [runToHalt?, replayNative?, h, Option.bind_eq_some_iff]
        rintro halt rfl
        exact h halt
    | cons e rest =>
      rw [show s.replayNative? policy program (e :: rest) =
        (s.nativeStep? policy program e).bind (fun a => a.replayNative? policy program rest) by rfl]
      by_cases h : s.host.exitCode.isSome
      · have off : s.nativeStep? policy program e = none := by
          cases step : s.nativeStep? policy program e with
          | none => rfl
          | some next =>
            have bad := (nextEvent?_eq_some_iff policy program s next e).mpr step
            rw [nextEvent?_of_stopped policy program h] at bad
            contradiction
        simp [runToHalt?, h, off]
      · simp only [runToHalt?, h, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff,
          Prod.exists, pure, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
          List.length_cons, Nat.succ_le_succ_iff]
        constructor
        · rintro ⟨_, a, first, _, _, tail, ⟨rfl, rfl⟩, rfl⟩
          obtain ⟨bound, stop, replay⟩ := (ih a _).mp tail
          exact ⟨bound, stop, a, (nextEvent?_eq_some_iff ..).mp first, replay⟩
        · rintro ⟨bound, stop, a, step, replay⟩
          exact ⟨e, a, (nextEvent?_eq_some_iff ..).mpr step, rest, t,
            (ih a rest).mpr ⟨bound, stop, replay⟩, ⟨rfl, rfl⟩, rfl⟩

end ExecutionSnapshot
end SP1Clean.Semantics
