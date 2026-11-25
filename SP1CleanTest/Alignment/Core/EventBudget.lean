import SP1Clean.Export.NativeEndpointBudget
import SP1CleanTest.Core.ShardResources

/-! # One genuine HINT_READ distinguishes a one-event budget from an empty budget -/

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

end SP1CleanTest.Alignment.EventBudget
