import SP1Clean.Semantics.Execution.ArithmeticTape
import SP1Clean.Semantics.Execution.ExecutionFrame
import SP1Clean.FormalModel.Shard
import SP1Clean.Proofs.Sail.InstructionDecode

/-! # Exact sparse replay on arithmetic and host paths

The source supplies the checked image and complete boundary. The selection condition on ordinary
cuts reads the instruction in the committed image at the PC of each genuine path prefix. It
describes the families already implemented by this partial producer. It imposes no conditions on
host labels, successor states or computed rows.
-/

namespace SP1Clean.TraceGen.ArithmeticTape
open SP1Clean.Semantics Machine Soundness.Target LeanRV64D Advance FormalModel.Shard ExecutionSnapshot

/-- The executable parser at the actual PC selects a generated integer-arithmetic constructor. -/
def ArithmeticAt (program : GuestProgram) (state : SailState) : Prop :=
  ∃ pc word i, state.regs.get? Register.PC = some pc ∧ program.fetchWord pc = some word ∧
    InstructionDecode.decode word = some i ∧ ArithmeticInstruction i

/-- Every ordinary label on the supplied tape visits an arithmetic PC. -/
def ArithmeticCuts (policy : HostPolicy) (program : GuestProgram) (source : ExecutionState)
    (events : List ExecutionEvent) : Prop :=
  ∀ cut state, events[cut]? = some .ordinary →
    replayEvents? policy program source (events.take cut) = some state → ArithmeticAt program state.sail

private theorem guard_no_ecall {program : GuestProgram} {source : SailSnapshot} {pc : BitVec 64} {word : BitVec 32}
    (atPc : source.registers.get? Register.PC = some pc) (fetch : program.fetchWord pc = some word)
    (ordinary : word ≠ ECALL_ENC) : ¬ AboutToExecuteEcall program source.realize := by
  rintro ⟨pc', atPc', found⟩
  obtain rfl := Option.some.inj (atPc'.symm.trans atPc)
  exact ordinary (Option.some.inj (fetch.symm.trans found))

private theorem registers_realize (source : SailSnapshot) : source.realize.get_reg? = source.skeleton.get_reg? := by
  funext index
  simp only [SailState.get_reg?, SailSnapshot.realize, SailSnapshot.skeleton]

private theorem ordinary_sound {source final : ExecutionSnapshot} {program : GuestProgram} {host : HostPolicy}
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded program source.realize.sail)
    (ran : arithmeticStep? host program source = some final) :
    ExecutionStep host program source.realize .ordinary final.realize ∧ ArithmeticAt program source.realize.sail := by
  unfold arithmeticStep? at ran
  split at ran
  next => contradiction
  next live =>
    simp only [bind, Option.bind_eq_some_iff] at ran
    obtain ⟨pc, atPc, word, fetch, i, parsed, ran⟩ := ran
    split at ran
    next => contradiction
    next guards =>
      have checked : word ≠ ECALL_ENC ∧ InstructionWrite.check host.memory.readOnly source.sail.skeleton.get_reg? i = true := by
        simpa only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] using guards
      obtain ⟨next, built, done⟩ := Option.bind_eq_some_iff.mp ran
      obtain rfl := (Option.some.inj done).symm
      have action := SailSnapshot.arithmeticRetire?_arithmetic built
      have official := SailDecode.instructionDecode_agrees _ _ parsed
      obtain ⟨actual, candidate, normal⟩ := source.sail.arithmeticRetire?_normal action cfg loaded atPc fetch official
      obtain rfl := Option.some.inj (candidate.symm.trans built)
      have running : source.host.exitCode = none := by
        cases eq : source.host.exitCode <;> simp_all
      have permits : InstructionWrite.check host.memory.readOnly source.sail.realize.get_reg? i = true := by
        rw [registers_realize]
        exact checked.2
      exact ⟨.ordinary running (guard_no_ecall atPc fetch checked.1) normal
        ⟨pc, word, i, atPc, fetch, official, permits⟩, ⟨pc, word, i, atPc, fetch, parsed, action⟩⟩

private theorem ordinary_complete {source : ExecutionSnapshot} {target : ExecutionState} {program : GuestProgram} {host : HostPolicy}
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded program source.realize.sail)
    (step : ExecutionStep host program source.realize .ordinary target) (family : ArithmeticAt program source.realize.sail) :
    ∃ final, arithmeticStep? host program source = some final ∧ final.realize = target := by
  obtain ⟨pc, word, i, atPc, fetched, parsed, action⟩ := family
  cases step with
  | ordinary running noEcall normal permitted =>
    have official := SailDecode.instructionDecode_agrees _ _ parsed
    obtain ⟨next, first, retired⟩ := source.sail.arithmeticRetire?_normal action cfg loaded atPc fetched official
    have noWord : word ≠ ECALL_ENC := fun same => noEcall ⟨pc, atPc, same ▸ fetched⟩
    have allowed := permitted.check cfg atPc fetched official
    have ready : source.sail.registers.get? .PC = some pc := atPc
    have sparse : InstructionWrite.check host.memory.readOnly source.sail.skeleton.get_reg? i = true := by
      rw [← registers_realize]
      exact allowed
    have live : source.host.exitCode = none := running
    let final : ExecutionSnapshot := ⟨next, source.host, source.clock + ordinarySchedule.duration⟩
    have ran : arithmeticStep? host program source = some final := by
      simp [arithmeticStep?, live, ready, fetched, parsed, noWord, sparse, first, final]
    exact ⟨final, ran, ((ExecutionStep.ordinary running noEcall retired permitted).deterministic
      (.ordinary running noEcall normal permitted)).2⟩

private theorem cuts_cons {host : HostPolicy} {program : GuestProgram} {source middle : ExecutionState}
    {event : ExecutionEvent} {rest : List ExecutionEvent} (step : ExecutionStep host program source event middle) :
    ArithmeticCuts host program source (event :: rest) ↔
      (event = .ordinary → ArithmeticAt program source.sail) ∧ ArithmeticCuts host program middle rest := by
  constructor
  · intro all
    refine ⟨fun first => all 0 source (by simp only [List.getElem?_cons_zero, first]) rfl, ?_⟩
    intro n state atCut reached
    exact all (n + 1) state atCut (by simpa only [List.take_succ_cons, replayEvents?, step.replay, Option.bind_some] using reached)
  · rintro ⟨head, tail⟩ n state atCut reached
    cases n with
    | zero =>
      cases Option.some.inj reached
      exact head (Option.some.inj atCut)
    | succ n =>
      exact tail n state atCut (by simpa only [List.take_succ_cons, replayEvents?, step.replay, Option.bind_some] using reached)

private theorem replay_iff {image : ProgramImage} (valid : image.Valid) {host : HostPolicy}
    (upper : host.memory.upper = 2 ^ 48)
    (protects : ∀ address, image.readOnly address = true → host.memory.readOnly address = true)
    (source : ExecutionSnapshot) (target : ExecutionState) (events : List ExecutionEvent)
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail) :
    (∃ final, replayArithmetic? host (image.toGuestProgram valid) source events = some final ∧ final.realize = target) ↔
      ExecutionPath host (image.toGuestProgram valid) source.realize events target ∧
      ArithmeticCuts host (image.toGuestProgram valid) source.realize events := by
  let program := image.toGuestProgram valid
  induction events generalizing source with
  | nil =>
    simp only [replayArithmetic?, Option.some.injEq, exists_eq_left', ExecutionPath.nil_iff]
    exact ⟨fun h => ⟨h.symm, fun n _ present => by simp at present⟩, fun h => h.1.symm⟩
  | cons event rest ih =>
    have atNext {middle : ExecutionSnapshot} (step : ExecutionStep host program source.realize event middle.realize) :=
      let frame := step.frame cfg loaded
      ih middle frame.1 (image.romLoaded_of_readOnly valid (fun addr h => frame.2 addr (protects addr h)) loaded)
    constructor
    · rintro ⟨final, ran, rfl⟩
      cases event with
      | ordinary =>
        obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨step, family⟩ := ordinary_sound cfg loaded first
        obtain ⟨path, cuts⟩ := (atNext step).mp ⟨final, tail, rfl⟩
        exact ⟨.cons step path, (cuts_cons step).mpr ⟨fun _ => family, cuts⟩⟩
      | syscall call =>
        obtain ⟨⟨middle, actual⟩, first, tail⟩ := Option.bind_eq_some_iff.mp ran
        dsimp only at tail
        split at tail
        next equal =>
          change actual = call at equal
          subst actual
          have step := hostStep?_sound upper first
          obtain ⟨path, cuts⟩ := (atNext step).mp ⟨final, tail, rfl⟩
          exact ⟨.cons step path, (cuts_cons step).mpr ⟨nofun, cuts⟩⟩
        next => contradiction
    · rintro ⟨path, family⟩
      cases path with
      | cons step path =>
        obtain ⟨head, cuts⟩ := (cuts_cons step).mp family
        cases event with
        | ordinary =>
          obtain ⟨middle, first, rfl⟩ := ordinary_complete cfg loaded step (head rfl)
          obtain ⟨final, tail, finalEq⟩ := (atNext step).mpr ⟨path, cuts⟩
          exact ⟨final, by simp [replayArithmetic?, first, tail], finalEq⟩
        | syscall call =>
          cases step with
          | syscall ran =>
            obtain ⟨middle, first, same⟩ := hostStep?_complete upper ran
            have step := hostStep?_sound upper first
            obtain ⟨final, tail, finalEq⟩ := (atNext step).mpr ⟨same ▸ path, same ▸ cuts⟩
            exact ⟨final, by simp [replayArithmetic?, first, tail], finalEq⟩

/-- The arithmetic/host replayer constructs a finite representative of the actual final state
exactly on its implemented instruction domain. A checked starting boundary suffices at every cut. -/
theorem replayArithmetic?_iff (p : ℕ) (image : ProgramImage) (source : ExecutionSnapshot)
    (target : ExecutionState) (events : List ExecutionEvent) (initial : ExecutionSourceValid image source) :
    (∃ final, replayArithmetic? (policy p image) image.program source events = some final ∧ final.realize = target) ↔
      ExecutionPath (policy p image) image.program source.realize events target ∧
      ArithmeticCuts (policy p image) image.program source.realize events := by
  rw [image.program_eq initial.1.1]
  exact replay_iff initial.1.1 rfl (fun _ h => h) source target events initial.configured initial.romLoaded

/-- Compare the concrete result with a declared complete sparse endpoint without materializing
Sail memory. The comparison accepts exactly the arithmetic/host paths to that endpoint. -/
theorem replayArithmetic?_equivalent_iff (p : ℕ) (image : ProgramImage) (source target : ExecutionSnapshot)
    (events : List ExecutionEvent) (initial : ExecutionSourceValid image source) :
    (replayArithmetic? (policy p image) image.program source events).any (·.equivalent target) = true ↔
      ExecutionPath (policy p image) image.program source.realize events target.realize ∧
      ArithmeticCuts (policy p image) image.program source.realize events := by
  rw [← replayArithmetic?_iff p image source target.realize events initial, Option.any_eq_true]
  exact exists_congr fun final => and_congr_right fun _ => equivalent_iff final target

end SP1Clean.TraceGen.ArithmeticTape
