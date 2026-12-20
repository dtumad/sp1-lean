module

import SP1Clean.Export.NativeEndpointBudget
public import SP1Clean.Export.NativeEventSoundness
import SP1CleanTest.Core.ShardResources
public import SP1Clean.Soundness.Shard.Contract

/-! # One genuine HINT_READ distinguishes a one-event budget from an empty budget -/

public section

open Clean

namespace SP1CleanTest.Alignment.EventBudget
open Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.FormalModel.Shard
open SP1Clean.Export SP1Clean.Soundness

/-- For the concrete HINT_READ, a complete compiler at one event and raw soundness at zero
events cannot coexist on the endpoint-only verifier. This result needs no assumed accepted witness. -/
theorem one_event_requires_count_check :
    ∃ (ctx : InstalledAssembly.Context) (call : CoreSyscallEvent), ctx.limits.events = 1 ∧
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target [.syscall call] ∧
      ¬(Nonempty (Shard.CompilerTarget (NativeShard.assembly ctx) ctx.limits ctx.commitments ctx.image ctx.source ctx.target) ∧
        Shard.SoundnessTarget (NativeShard.assembly {ctx with limits.events := 0}) {ctx.limits with events := 0}
          ctx.commitments ctx.image ctx.source ctx.target) := by
  obtain ⟨image,source,target,limits,commitments,call,advances,one,ran⟩ := SP1CleanTest.Core.ShardResources.one_hint_release
  let ctx : InstalledAssembly.Context := ⟨image,source,target,commitments,limits⟩
  refine ⟨ctx,call,one,ran,?_⟩
  rintro ⟨⟨compiler⟩,sound⟩
  obtain ⟨n,_,accepted⟩ := compiler.completeness ctx.header ⟨[.syscall call],Shard.interpretation_iff.mpr ⟨rfl,ran⟩⟩
  obtain ⟨same,noRun⟩ := NativeShard.zero_event_obstruction ctx advances accepted
  obtain ⟨es,interpretation⟩ := sound ctx.header n trivial same
  exact noRun ⟨es,(Shard.interpretation_iff.mp interpretation).2⟩

/-- The enlarged verifier rejects a zero-event claim at every header and set of heights
for the two actual endpoints of the one-HINT_READ execution. -/
theorem counted_verifier_rejects_zero :
    ∃ (ctx : InstalledAssembly.Context) (call : CoreSyscallEvent), ctx.limits.events = 1 ∧
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target [.syscall call] ∧
      ∀ header heights, ¬(NativeShard.withEventCounter {ctx with limits.events := 0}).Statement .logUp header heights := by
  obtain ⟨image,source,target,limits,commitments,call,advances,one,ran⟩ := SP1CleanTest.Core.ShardResources.one_hint_release
  let ctx : InstalledAssembly.Context := ⟨image,source,target,commitments,limits⟩
  refine ⟨ctx,call,one,ran,?_⟩
  intro header heights accepted
  obtain ⟨events,facts,bounded⟩ := NativeShard.withEventCounter_soundness accepted
  obtain rfl : events = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bounded)
  have clock := facts.executes.clock
  change target.clock = source.clock + _ at clock
  simp only [List.map_nil,List.sum_nil,Nat.add_zero] at clock
  omega

end SP1CleanTest.Alignment.EventBudget
