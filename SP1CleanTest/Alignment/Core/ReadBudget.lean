module

meta import SP1Clean.Semantics.Resources.ResourceUsage
meta import SP1Clean.Semantics.Resources.ExecutionResources
meta import SP1Clean.Semantics.ISA.SyscallCode
meta import SP1Clean.Semantics.Execution.SourceExecution
meta import SP1Clean.Semantics.Execution.ProgramImage
meta import SP1Clean.Semantics.Execution.EventExecution
meta import SP1Clean.FormalModel.Shard
meta import LeanRV64D.Defs
meta import SP1Clean.Export.NativeCumulativeSoundness
meta import SP1Clean.Export.NativeReadBudget
public import SP1Clean.FormalModel.ShardRelease
public import SP1Clean.Math.SP1Field
import SP1Clean.Export.NativeReadBudget
public import SP1Clean.Proofs.Operations.CumulativeBudget
public import SP1Clean.Export.NativeCumulativeSoundness
public import SP1Clean.Soundness.Shard.Contract

/-! # A one-byte stdout write distinguishes independent public read limits -/

public section

open Clean

namespace SP1CleanTest.Alignment.ReadBudget
open SP1Clean SP1Clean.Semantics SP1Clean.Machine LeanRV64D
open FormalModel.Shard SP1Clean.Export SP1Clean.Soundness

def image : ProgramImage := ⟨[(65536, 0x73)], 65536, []⟩
def source : ExecutionSnapshot where
  sail := {
    registers := ((((configuredState 65536).regs.insert .x5 2).insert .x10 1).insert .x11 65536).insert .x12 1
    memory := ⟨[(65536, 0x73)]⟩ }
  host := {}
  clock := 9

private theorem valid : ExecutionSourceValid image source :=
  (checkExecutionSource_iff _ _).mp (by native_decide)

private def execution : HostExecution :=
  ⟨.write, 1, 65536, 2, ⟨{ source.host with stdout := [0x73] }, none⟩⟩
def target : ExecutionSnapshot :=
  ⟨execution.applySnapshot source.sail 65536, execution.effect.state, source.clock + 264⟩
private def event : CoreSyscallEvent := execution.toEvent source.clock 65536
def limits : ResourceLimits := ⟨1, 264, 1, 0, 0, 0, 0, 0, 1, 200, 4096, 65536⟩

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
private theorem admissible : AdmissibleExecution limits SP1Prime image source target [.syscall event] := by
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

def commitments : CommitmentStatement :=
  ⟨Vector.replicate 8 0, Vector.replicate 8 0, false, false⟩

private theorem release :
    ReleaseStatementExecution limits SP1Prime commitments image source target [.syscall event] := by
  refine ⟨⟨admissible, ExecutionPath.releaseLinks_of_no_ordinary (by simp)⟩, ?_, ?_⟩
  · intro i
    change (Vector.replicate 8 (0 : BitVec 32))[i].toNat < SP1Prime
    simp [SP1Prime]
  · intro e member
    obtain rfl := List.mem_singleton.mp member
    have noCommit : event.rawCode ≠ SyscallKind.commit.code := by native_decide
    have noDeferred : event.rawCode ≠ SyscallKind.commitDeferred.code := by native_decide
    exact ⟨fun code => (noCommit code).elim,fun code => (noDeferred code).elim⟩

private theorem costs_one :
    executionResources (policy SP1Prime image) image.program source.realize [.syscall event] .readBytes = 1 := by
  rw [measured]
  native_decide

private theorem tape_cost (events : List ExecutionEvent) (run : Executes SP1Prime image source target events) (small : events.length ≤ 1) :
    executionResources (policy SP1Prime image) image.program source.realize events .readBytes = 1 := by
  have nonempty : events ≠ [] := by
    rintro rfl
    have clock := run.clock
    change target.clock = source.clock + _ at clock
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at clock
    exact (by decide : target.clock ≠ source.clock) clock
  have pos := List.length_pos_iff.mpr nonempty
  have eq := (run.2.deterministic admissible.1.2 (by simpa using Nat.le_antisymm small pos)).1
  subst events
  exact costs_one

private theorem zero_blocks_all :
    ¬ ∃ events, ReleaseStatementExecution {limits with readBytes := 0} SP1Prime commitments image source target events := by
  rintro ⟨events,run⟩
  have exactCost := tape_cost events run.1.1.1 run.1.1.work.1
  have bound := run.1.1.2.2.1 .readBytes
  change executionResources (policy SP1Prime image) image.program source.realize events .readBytes ≤ 0 at bound
  omega

/-- The same one-byte stdout execution is rejected at zero by the installed resource verifier
on every physical header and height assignment. -/
theorem cumulative_rejects_zero :
    let ctx : InstalledAssembly.Context := ⟨image,source,target,commitments,{limits with readBytes := 0}⟩
    ∀ header heights, ¬ (NativeShard.withCumulativeResources ctx).Statement .logUp header heights := by
  intro ctx header heights accepted
  obtain ⟨events,facts,count,reads⟩ := NativeShard.withCumulativeResources_soundness accepted
  have cost := tape_cost events facts.executes count
  change executionResources (policy SP1Prime image) image.program source.realize events .readBytes ≤ 0 at reads
  omega

/-- The event-counted verifier cannot both compile this genuine one-byte stdout WRITE and
exclude resource-invalid tapes at a read limit of zero. -/
theorem one_read_requires_count_check :
    ∃ (ctx : InstalledAssembly.Context) (call : CoreSyscallEvent), ctx.limits.readBytes = 1 ∧
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target [.syscall call] ∧
      ¬(Nonempty (Shard.CompilerTarget (NativeShard.withEventCounter ctx) ctx.limits ctx.commitments ctx.image ctx.source ctx.target) ∧
        Shard.SoundnessTarget (NativeShard.withEventCounter {ctx with limits.readBytes := 0}) {ctx.limits with readBytes := 0}
          ctx.commitments ctx.image ctx.source ctx.target) := by
  let ctx : InstalledAssembly.Context := ⟨image,source,target,commitments,limits⟩
  refine ⟨ctx,event,rfl,release,?_⟩
  rintro ⟨⟨compiler⟩,sound⟩
  obtain ⟨heights,_,accepted⟩ := compiler.completeness ctx.header ⟨[.syscall event],Shard.interpretation_iff.mpr ⟨rfl,release⟩⟩
  rw [NativeShard.withEventCounter_readBytes] at sound
  obtain ⟨events,h⟩ := sound ctx.header heights trivial accepted
  exact zero_blocks_all ⟨events,(Shard.interpretation_iff.mp h).2⟩

/-- Two representable charges can sum to zero as a field element. The shared accumulator
still requires the full natural budget, and accepts an independently larger ceiling. -/
theorem accumulator_crosses_characteristic :
    let charges := [SP1Prime-1,1]
    (charges.map (fun n => (n : ZMod SP1Prime))).sum = 0 ∧
      (∃ rows stop, CumulativeBudget.Accounts (p := SP1Prime) (SP1Prime+9) charges rows stop) ∧
      ¬∃ rows stop, CumulativeBudget.Accounts (p := SP1Prime) 0 charges rows stop := by
  dsimp only
  have fit : [SP1Prime-1,1].sum < 2^48 := by decide
  rw [CumulativeBudget.accounts_iff _ _ fit,CumulativeBudget.accounts_iff _ _ fit]
  decide

end SP1CleanTest.Alignment.ReadBudget
