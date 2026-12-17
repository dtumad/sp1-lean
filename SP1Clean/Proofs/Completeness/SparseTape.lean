module

public import SP1Clean.Semantics.Execution.SparseTape
import SP1Clean.Semantics.Execution.ExecutionFrame
public import SP1Clean.FormalModel.Shard
import SP1Clean.Proofs.Sail.InstructionDecode

/-! # Constructive replay of every natively encoded execution path

Starting with the checked sparse source, the event list determines each complete finite boundary.
The proof threads ROM protection and platform configuration through actual execution, dispatches
ordinary instructions by their existing route, and compares each full host event with runtime output.
-/

public section

namespace SP1Clean.TraceGen.SparseTape
open SP1Clean.Semantics Machine LeanRV64D Advance FormalModel.Shard ExecutionSnapshot

private theorem families {i : instruction} (routed : (instructionRouteId i).isSome = true) :
    ArithmeticInstruction i ∨ ControlFlowInstruction i ∨ SailSnapshot.MemoryInstruction i := by
  unfold instructionRouteId at routed
  cases key : instructionRouteKey i with
  | none => simp [key] at routed
  | some _ =>
    simp only [instructionRouteKey] at key
    split at key <;> first | exact Or.inl trivial | exact Or.inr (Or.inl trivial) | exact Or.inr (Or.inr trivial) | contradiction

private theorem arithmetic_eq {i : instruction} (a : ArithmeticInstruction i) (s : SailSnapshot) (pc : BitVec 64) :
    s.retire? pc i = s.arithmeticRetire? pc i ∧ instructionMemoryEncoded s.realize.get_reg? i := by
  unfold ArithmeticInstruction at a
  split at a <;> first | exact ⟨rfl, trivial⟩ | contradiction

private theorem control_eq {i : instruction} (a : ControlFlowInstruction i) (s : SailSnapshot) (pc : BitVec 64) :
    s.retire? pc i = s.controlRetire? pc i ∧ instructionMemoryEncoded s.realize.get_reg? i := by
  unfold ControlFlowInstruction at a
  split at a <;> first | exact ⟨rfl, trivial⟩ | contradiction

private theorem memory_eq {i : instruction} (a : SailSnapshot.MemoryInstruction i) (s : SailSnapshot) (pc : BitVec 64) :
    s.retire? pc i = s.memoryRetire? pc i := by
  unfold SailSnapshot.MemoryInstruction at a
  split at a <;> first | rfl | contradiction

private theorem retire_sound {s out : SailSnapshot} {program : GuestProgram} {pc : BitVec 64} {word : BitVec 32}
    {i : instruction} (cfg : SailConfigured s.realize) (loaded : RomLoaded program s.realize)
    (atPc : s.registers.get? Register.PC = some pc) (fetched : program.fetchWord pc = some word)
    (decoded : ConfiguredDecode word i) (routed : (instructionRouteId i).isSome = true) (ran : s.retire? pc i = some out) :
    instructionMemoryEncoded s.realize.get_reg? i ∧ SailRetiresNormally s.realize out.realize := by
  rcases families routed with a | c | m
  · obtain ⟨final, same, normal⟩ := s.arithmeticRetire?_normal a cfg loaded atPc fetched decoded
    obtain ⟨sel, encoded⟩ := arithmetic_eq a s pc
    exact ⟨encoded, Option.some.inj (same.symm.trans (sel ▸ ran)) ▸ normal⟩
  · obtain ⟨sel, encoded⟩ := control_eq c s pc
    exact ⟨encoded, SailSnapshot.controlRetire?_sound cfg loaded atPc fetched decoded (sel ▸ ran)⟩
  · exact SailSnapshot.memoryRetire?_sound cfg loaded atPc fetched decoded (memory_eq m s pc ▸ ran)

private theorem normal_unique {s a b : SailState} (ha : SailRetiresNormally s a) (hb : SailRetiresNormally s b) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, first⟩ := ha
  obtain ⟨_, _, _, _, _, _, _, second⟩ := hb
  exact (EStateM.Result.ok.inj (first.symm.trans second)).2

private theorem retire_complete {s : SailSnapshot} {target : SailState} {program : GuestProgram}
    {pc : BitVec 64} {word : BitVec 32} {i : instruction} (cfg : SailConfigured s.realize)
    (loaded : RomLoaded program s.realize) (atPc : s.registers.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decoded : ConfiguredDecode word i)
    (supported : instructionImageOK i = true) (routed : (instructionRouteId i).isSome = true)
    (encoded : instructionMemoryEncoded s.realize.get_reg? i) (normal : SailRetiresNormally s.realize target) :
    ∃ out, s.retire? pc i = some out ∧ out.realize = target := by
  rcases families routed with a | c | m
  · rw [(arithmetic_eq a s pc).1]
    obtain ⟨out, ran, retired⟩ := s.arithmeticRetire?_normal a cfg loaded atPc fetched decoded
    exact ⟨out, ran, normal_unique retired normal⟩
  · rw [(control_eq c s pc).1]
    exact SailSnapshot.controlRetire?_complete c cfg loaded atPc fetched decoded normal
  · rw [memory_eq m s pc]
    obtain ⟨out, ran, retired⟩ := s.memoryRetire?_normal cfg loaded atPc fetched decoded m supported encoded
    exact ⟨out, ran, normal_unique retired normal⟩

private theorem guard_no_ecall {program : GuestProgram} {source : SailSnapshot} {pc : BitVec 64} {word : BitVec 32}
    (atPc : source.registers.get? Register.PC = some pc) (fetch : program.fetchWord pc = some word)
    (ordinary : word ≠ ECALL_ENC) : ¬ AboutToExecuteEcall program source.realize := by
  rintro ⟨pc', atPc', found⟩
  obtain rfl := Option.some.inj (atPc'.symm.trans atPc)
  exact ordinary (Option.some.inj (fetch.symm.trans found))

private theorem ordinary_sound {source final : ExecutionSnapshot} {program : GuestProgram} {host : HostPolicy}
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded program source.realize.sail)
    (ran : ordinaryStep? host program source = some final) :
    ExecutionStep host program source.realize .ordinary final.realize ∧ ordinaryEncodedAt program source.realize.sail := by
  unfold ordinaryStep? at ran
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
      have official := SailDecode.instructionDecode_agrees _ _ parsed
      obtain ⟨supported, routed⟩ := InstructionWrite.check_supported _ _ _ checked.2
      obtain ⟨memory, normal⟩ := retire_sound cfg loaded atPc fetch official routed built
      have running : source.host.exitCode = none := by
        cases eq : source.host.exitCode <;> simp_all
      have permits : InstructionWrite.check host.memory.readOnly source.sail.realize.get_reg? i = true := by
        rw [SailSnapshot.get_reg?_realize]
        exact checked.2
      exact ⟨.ordinary running (guard_no_ecall atPc fetch checked.1) normal
        ⟨pc, word, i, atPc, fetch, official, permits⟩, ⟨pc, word, i, atPc, fetch, official, supported, routed, memory⟩⟩

private theorem ordinary_complete {source : ExecutionSnapshot} {target : ExecutionState} {image : ProgramImage}
    {valid : image.Valid} (decodable : image.Decodable) {host : HostPolicy}
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail)
    (step : ExecutionStep host (image.toGuestProgram valid) source.realize .ordinary target)
    (encoding : ordinaryEncodedAt (image.toGuestProgram valid) source.realize.sail) :
    ∃ final, ordinaryStep? host (image.toGuestProgram valid) source = some final ∧ final.realize = target := by
  obtain ⟨pc, word, i, atPc, fetched, decoded, supported, routed, encoded⟩ := encoding
  have listed : (pc, word) ∈ image.rom := by
    obtain ⟨r, found, contents⟩ := Option.map_eq_some_iff.mp fetched
    have addr : r.1 = pc := eq_of_beq (List.find?_some (p := fun r : BitVec 64 × BitVec 32 => r.1 == pc) found)
    exact (Prod.ext addr contents : r = (pc, word)) ▸ List.mem_of_find?_eq_some found
  obtain ⟨parsedInst, parsed⟩ := Option.isSome_iff_exists.mp (decodable _ listed)
  have same := (SailDecode.instructionDecode_agrees _ _ parsed _ cfg).symm.trans (decoded _ cfg)
  cases (EStateM.Result.ok.inj same).1
  cases step with
  | ordinary running noEcall normal permitted =>
    obtain ⟨next, first, finalEq⟩ := retire_complete cfg loaded atPc fetched decoded supported routed encoded normal
    have noWord : word ≠ ECALL_ENC := fun same => noEcall ⟨pc, atPc, same ▸ fetched⟩
    have allowed := permitted.check cfg atPc fetched decoded
    have ready : source.sail.registers.get? .PC = some pc := atPc
    have sparse : InstructionWrite.check host.memory.readOnly source.sail.skeleton.get_reg? i = true := by
      rw [← SailSnapshot.get_reg?_realize]
      exact allowed
    have live : source.host.exitCode = none := running
    let final : ExecutionSnapshot := ⟨next, source.host, source.clock + ordinarySchedule.duration⟩
    exact ⟨final, by simp [ordinaryStep?, live, ready, fetched, parsed, noWord, sparse, first, final],
      congrArg (fun t => (⟨t, source.host, source.clock + ordinarySchedule.duration⟩ : ExecutionState)) finalEq⟩

/-- Successful replay of one label retires the real instruction or host call at its encoded source. -/
theorem nativeStep?_sound {source final : ExecutionSnapshot} {program : GuestProgram} {host : HostPolicy}
    {event : ExecutionEvent} (upper : host.memory.upper = 2 ^ 48)
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded program source.realize.sail)
    (ran : nativeStep? host program source event = some final) :
    ExecutionStep host program source.realize event final.realize ∧ eventEncodedAt program source.realize event := by
  unfold nativeStep? at ran
  split at ran
  next phase =>
    cases event with
    | ordinary =>
      obtain ⟨step, encoded⟩ := ordinary_sound cfg loaded ran
      exact ⟨step, phase, fun _ => encoded⟩
    | syscall call =>
      obtain ⟨⟨next, actual⟩, first, equal⟩ := Option.bind_eq_some_iff.mp ran
      dsimp only at equal
      split at equal
      next same =>
        subst actual
        cases Option.some.inj equal
        exact ⟨hostStep?_sound upper first, phase, nofun⟩
      next => contradiction
  next => contradiction

/-- From a protected checked image, each encoded legal step constructs its exact finite successor. -/
theorem nativeStep?_complete {source : ExecutionSnapshot} {target : ExecutionState} {image : ProgramImage}
    {valid : image.Valid} (decodable : image.Decodable) {host : HostPolicy} {event : ExecutionEvent}
    (upper : host.memory.upper = 2 ^ 48) (cfg : SailConfigured source.realize.sail)
    (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail)
    (step : ExecutionStep host (image.toGuestProgram valid) source.realize event target)
    (encoded : eventEncodedAt (image.toGuestProgram valid) source.realize event) :
    ∃ final, nativeStep? host (image.toGuestProgram valid) source event = some final ∧ final.realize = target := by
  have phase : source.clock % 8 = 1 := encoded.1
  cases event with
  | ordinary =>
    simpa only [nativeStep?, phase, ↓reduceIte] using ordinary_complete decodable cfg loaded step (encoded.2 rfl)
  | syscall call =>
    cases step with
    | syscall ran =>
      obtain ⟨middle, first, same⟩ := hostStep?_complete upper ran
      exact ⟨middle, by simp [nativeStep?, phase, first], same⟩

private theorem replay_iff {image : ProgramImage} (valid : image.Valid) (decodable : image.Decodable) {host : HostPolicy}
    (upper : host.memory.upper = 2 ^ 48)
    (protects : ∀ address, image.readOnly address = true → host.memory.readOnly address = true)
    (source : ExecutionSnapshot) (target : ExecutionState) (events : List ExecutionEvent)
    (cfg : SailConfigured source.realize.sail) (loaded : RomLoaded (image.toGuestProgram valid) source.realize.sail) :
    (∃ final, replayNative? host (image.toGuestProgram valid) source events = some final ∧ final.realize = target) ↔
      ExecutionPath host (image.toGuestProgram valid) source.realize events target ∧
      ExecutionPath.Encoded host (image.toGuestProgram valid) source.realize events := by
  let program := image.toGuestProgram valid
  induction events generalizing source with
  | nil =>
    simp only [replayNative?, List.foldlM_nil, pure, Option.some.injEq, exists_eq_left', ExecutionPath.nil_iff,
      ExecutionPath.encoded_nil, and_true, eq_comm]
  | cons event rest ih =>
    have atNext {middle : ExecutionSnapshot} (step : ExecutionStep host program source.realize event middle.realize) :=
      let frame := step.frame cfg loaded
      ih middle frame.1 (image.romLoaded_of_readOnly valid (fun addr h => frame.2 addr (protects addr h)) loaded)
    constructor
    · rintro ⟨final, ran, rfl⟩
      obtain ⟨middle, first, tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨step, head⟩ := nativeStep?_sound upper cfg loaded first
      obtain ⟨path, cuts⟩ := (atNext step).mp ⟨final, tail, rfl⟩
      exact ⟨.cons step path, (ExecutionPath.encoded_cons_iff step).mpr ⟨head, cuts⟩⟩
    · rintro ⟨path, encoded⟩
      cases path with
      | cons step path =>
        obtain ⟨head, cuts⟩ := (ExecutionPath.encoded_cons_iff step).mp encoded
        obtain ⟨middle, first, same⟩ := nativeStep?_complete decodable upper cfg loaded step head
        subst_vars
        obtain ⟨final, tail, finalEq⟩ := (atNext step).mpr ⟨path, cuts⟩
        exact ⟨final, by simp only [replayNative?, List.foldlM_cons, first]; exact tail, finalEq⟩

/-- Replay constructs a finite representative of the complete final state exactly for the native
encoding of the given official execution path. The checked starting boundary suffices for every cut. -/
theorem replayNative?_iff (p : ℕ) (image : ProgramImage) (source : ExecutionSnapshot)
    (target : ExecutionState) (events : List ExecutionEvent) (initial : ExecutionSourceValid image source) :
    (∃ final, replayNative? (policy p image) image.program source events = some final ∧ final.realize = target) ↔
      ExecutionPath (policy p image) image.program source.realize events target ∧
      ExecutionPath.Encoded (policy p image) image.program source.realize events := by
  rw [image.program_eq initial.1.1]
  exact replay_iff initial.1.1 initial.1.2.1 rfl (fun _ h => h) source target events initial.configured initial.romLoaded

/-- The finite endpoint comparison authenticates the complete Sail and host states, including untouched memory. -/
theorem replayNative?_equivalent_iff (p : ℕ) (image : ProgramImage) (source target : ExecutionSnapshot)
    (events : List ExecutionEvent) (initial : ExecutionSourceValid image source) :
    (replayNative? (policy p image) image.program source events).any (·.equivalent target) = true ↔
      ExecutionPath (policy p image) image.program source.realize events target.realize ∧
      ExecutionPath.Encoded (policy p image) image.program source.realize events := by
  rw [← replayNative?_iff p image source target.realize events initial, Option.any_eq_true]
  exact exists_congr fun final => and_congr_right fun _ => equivalent_iff final target

/-- Every admissible mixed execution has its actual outgoing snapshot computed from the input tape. -/
theorem of_admissible {limits : ResourceLimits} {p : ℕ} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (execution : AdmissibleExecution limits p image source target events) :
    ∃ final, replayNative? (policy p image) image.program source events = some final ∧ final.realize = target.realize :=
  (replayNative?_iff _ _ _ _ _ execution.1.1).mpr ⟨execution.1.2, execution.2.1⟩

end SP1Clean.TraceGen.SparseTape
