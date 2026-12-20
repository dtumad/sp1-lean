module

meta import SP1Clean.FormalModel.ShardRelease
meta import SP1Clean.Math.SP1Field
meta import SP1Clean.Native.Operations.ResourceBoundary
public import SP1Clean.FormalModel.ShardRelease
public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Operations.ResourceBoundary
import SP1Clean.FormalModel.ShardResources

/-! # A nonempty bounded complete-state shard

The source clock is a continuing phase-one clock. A real padded HINT_READ reaches the supplied
full finite target; lowering the tick or byte ceiling rejects this same semantic tape.
-/

public section

open Clean

namespace SP1CleanTest.Core.ShardResources
open SP1Clean SP1Clean.Semantics SP1Clean.Machine LeanRV64D
open FormalModel.Shard

def image : ProgramImage := ⟨[(65536, 0x73)], 65536, []⟩
def source : ExecutionSnapshot where
  sail := {
    registers := (((configuredState 65536).regs.insert .x5 241).insert .x10 70000).insert .x11 8
    memory := ⟨[(65536, 0x73)]⟩ }
  host := { io.hints := [[1, 2, 3, 4, 5, 6, 7, 8]] }
  clock := 9

private theorem valid : ExecutionSourceValid image source :=
  (checkExecutionSource_iff _ _).mp (by native_decide)

def execution : HostExecution :=
  ⟨.hintRead, 70000, 8, 241,
    ⟨{ source.host with io.hints := [] }, some ⟨70000, hintWriteBytes [1, 2, 3, 4, 5, 6, 7, 8]⟩⟩⟩
def target : ExecutionSnapshot :=
  ⟨execution.applySnapshot source.sail 65536, execution.effect.state, source.clock + 264⟩
def event : CoreSyscallEvent := execution.toEvent source.clock 65536
def limits : ResourceLimits := ⟨1, 264, 0, 16, 0, 1, 8, 0, 0, 200, 4096, 65536⟩

private theorem step : ExecutionStep (policy SP1Prime image) image.program
    source.realize (.syscall event) target.realize :=
by
  apply ExecutionSnapshot.hostStep?_sound rfl
  have atPc : source.sail.registers.get? .PC = some 65536 := by native_decide
  have fetched : image.program.fetchWord 65536 = some ECALL_ENC := by native_decide
  have ran : source.host.run (policy SP1Prime image) source.sail.readContext = some execution := by native_decide
  simp only [ExecutionSnapshot.hostStep?, atPc, bind, Option.bind_some, fetched, ↓reduceIte, ran]
  rfl

private theorem measured :
    executionResources (policy SP1Prime image) image.program
      source.realize [.syscall event] =
        (source.resources.combine
          (source.host.eventResources (policy SP1Prime image) source.sail.readContext (.syscall event))).combine
          target.resources := by
  rw [executionResources_cons step, executionResources_nil, ResourceUsage.combine_zero,
    ExecutionSnapshot.resources_realize, ExecutionSnapshot.resources_realize,
    ExecutionSnapshot.eventResources_realize]

/-- Nonempty host execution inhabits the fixed native domain, with no compiler or witness premises. -/
theorem paddedHint_admissible : AdmissibleExecution limits SP1Prime image source target [.syscall event] := by
  refine ⟨⟨valid, .cons step (.nil _)⟩, ?_, ?_, ?_, ?_, by decide, by native_decide⟩
  · rw [ExecutionPath.encoded_cons_iff step]
    exact ⟨⟨by change 9 % 8 = 1; decide, by simp⟩, ExecutionPath.encoded_nil⟩
  · rw [measured]
    intro kind
    cases kind <;> native_decide
  · rw [ExecutionSnapshot.resources_realize]
    intro kind
    cases kind <;> native_decide
  · rw [ExecutionSnapshot.resources_realize]
    intro kind
    cases kind <;> native_decide

/-- A concrete single-event release statement for testing independent verifier work ceilings. -/
theorem one_hint_release :
    ∃ (image : ProgramImage) (source target : ExecutionSnapshot) (limits : ResourceLimits) (commitments : CommitmentStatement)
      (call : CoreSyscallEvent), source.clock < target.clock ∧ limits.events = 1 ∧
      ReleaseStatementExecution limits SP1Prime commitments image source target [.syscall call] := by
  let zero : CommitmentStatement := ⟨Vector.replicate 8 0,Vector.replicate 8 0,false,false⟩
  refine ⟨image,source,target,limits,zero,event,by decide,rfl,⟨paddedHint_admissible,ExecutionPath.releaseLinks_of_no_ordinary (by simp)⟩,?_,?_⟩
  · intro i
    change (Vector.replicate 8 (0 : BitVec 32))[i].toNat < SP1Prime
    simp [SP1Prime]
  · intro e member
    obtain rfl := List.mem_singleton.mp member
    have noCommit : event.rawCode ≠ SyscallKind.commit.code := by native_decide
    have noDeferred : event.rawCode ≠ SyscallKind.commitDeferred.code := by native_decide
    exact ⟨fun code => (noCommit code).elim,fun code => (noDeferred code).elim⟩

/-- Tight work limits reject the same actual path, independently of its endpoint or compiler. -/
theorem rejectsTickOverflow :
    ¬ AdmissibleExecution { limits with ticks := 263 } SP1Prime image source target [.syscall event] := by
  intro admitted
  have bound := admitted.work.2
  exact (by decide : ¬ (264 : ℕ) ≤ 263) bound

/-- The mandatory padding consumes the byte budget even when the hint length is word aligned. -/
theorem rejectsPaddingOverflow :
    ¬ AdmissibleExecution { limits with writeBytes := 15 } SP1Prime image source target [.syscall event] := by
  rintro ⟨_, _, fits, _⟩
  rw [measured] at fits
  have bound := fits .writeBytes
  have cost : (source.resources.combine
      (source.host.eventResources (policy SP1Prime image) source.sail.readContext (.syscall event))).combine
        target.resources .writeBytes = 16 := by native_decide
  rw [cost] at bound
  exact (by decide : ¬ (16 : ℕ) ≤ 15) bound

/-- Empty identities still account for incoming host state, with no active clock phase premise. -/
theorem stoppedIdentity :
    AdmissibleExecution limits SP1Prime image { source with host.exitCode := some 7, clock := 2 }
      { source with host.exitCode := some 7, clock := 2 } [] := by
  apply admissibleExecution_identity_iff.mpr
  refine ⟨(checkExecutionSource_iff _ _).mp (by native_decide), ?_⟩
  rw [ExecutionSnapshot.resources_realize]
  intro kind
  cases kind <;> native_decide

def header : SP1PublicIO (ZMod SP1Prime) :=
  ⟨9, 0, 0, 0, 0, 1, 0, 273, 0, 0, 0, 4, 1, 0, 0, 1, Vector.replicate 32 0, Vector.replicate 8 0, 0, 0⟩

/-- The nonempty semantic fixture passes the actual added verifier assertions. -/
theorem paddedHint_resourceChecks (data : ProverData (ZMod SP1Prime)) :
    (ResourceBoundary.checker limits source target).Checks header data := by
  apply (ResourceBoundary.checks_iff ..).mpr
  exact ⟨paddedHint_admissible.boundaryBounds, by unfold ResourceBoundary.ClockFor; decide⟩

/-- Tick overflow is rejected by raw constraints, independently of the old ensemble's witness. -/
theorem rawRejectsTickOverflow (data : ProverData (ZMod SP1Prime)) :
    ¬ (ResourceBoundary.checker { limits with ticks := 263 } source target).Checks header data := by
  rw [ResourceBoundary.checks_iff]
  intro checked
  exact (by decide : ¬ (264 : ℕ) ≤ 263) checked.1.2.2.2.1

/-- A changed public clock cannot be hidden behind a valid fixed-snapshot budget. -/
theorem rawRejectsClockMutation (data : ProverData (ZMod SP1Prime)) :
    ¬ (ResourceBoundary.checker limits source target).Checks
      { header with final_clk_0_16 := 274 } data := by
  rw [ResourceBoundary.checks_iff]
  intro checked
  exact (by unfold ResourceBoundary.ClockFor; decide :
    ¬ ResourceBoundary.ClockFor target { header with final_clk_0_16 := 274 }) checked.2

/-- Endpoint checks admit stopped identities without imposing a phase-one clock restriction. -/
theorem stoppedIdentity_resourceBounds : ResourceBoundary.checkBounds limits
    { source with host.exitCode := some 7, clock := 2 } { source with host.exitCode := some 7, clock := 2 } = true :=
  (ResourceBoundary.checkBounds_iff ..).mpr stoppedIdentity.boundaryBounds

/-- Boundary checks alone do not claim the cumulative padded-write bound: event enforcement
must reject this tape even though its endpoint payload fits. -/
theorem endpointChecks_doNotEnforceWriteWork :
    ResourceBoundary.checkBounds { limits with writeBytes := 15 } source target = true := by
  native_decide

/-- Host semantics itself permits phase two; the native AIR representation is a separate restriction. -/
theorem phaseTwo_executes : Executes SP1Prime image { source with clock := 2 } { target with clock := 266 }
    [.syscall (execution.toEvent 2 65536)] := by
  have sourceValid : ExecutionSourceValid image { source with clock := 2 } :=
    (checkExecutionSource_iff _ _).mp (by native_decide)
  have phaseStep : ExecutionStep (policy SP1Prime image) image.program
      { source with clock := 2 }.realize (.syscall (execution.toEvent 2 65536)) { target with clock := 266 }.realize := by
    apply ExecutionSnapshot.hostStep?_sound rfl
    have atPc : source.sail.registers.get? .PC = some 65536 := by native_decide
    have fetched : image.program.fetchWord 65536 = some ECALL_ENC := by native_decide
    have ran : source.host.run (policy SP1Prime image) source.sail.readContext = some execution := by native_decide
    simp only [ExecutionSnapshot.hostStep?, atPc, bind, Option.bind_some, fetched, ↓reduceIte, ran]
    rfl
  exact ⟨sourceValid, .cons phaseStep (.nil _)⟩

/-- A genuine phase-two host path cannot inhabit the faithful native CPU-row domain. -/
theorem phaseTwo_not_admissible :
    ¬ AdmissibleExecution limits SP1Prime image { source with clock := 2 } { target with clock := 266 }
      [.syscall (execution.toEvent 2 65536)] := by
  intro admitted
  have phase := (admitted.2.1 0 { source with clock := 2 }.realize _ rfl rfl).1
  exact (by decide : ¬ (2 : ℕ) % 8 = 1) phase

end SP1CleanTest.Core.ShardResources
