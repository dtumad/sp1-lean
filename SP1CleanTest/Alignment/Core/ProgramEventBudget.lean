module

public import SP1Clean.Proofs.Completeness.MixedProgramFetches
import SP1CleanTest.Core.ShardResources
public import ToClean.Air.WeightedCounterTable

/-! # The physical event counter on the one-HINT_READ budget regression -/

public section

open Clean hiding Table

namespace SP1CleanTest.Alignment.EventBudget
open Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.FormalModel.Shard SP1Clean.Channels SP1Clean.TraceGen
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩

/-- On the genuine one-event HINT_READ, a constrained counter for the actual compiled
Program ROM exists at precisely the nonzero ceilings, including ceilings larger than the
field. The table's existence at one and impossibility at zero follow on identical ROM rows. -/
theorem physical_hint_counter :
    ∃ (image : ProgramImage) (source target : ExecutionSnapshot) (limits : ResourceLimits) (call : CoreSyscallEvent)
      (run : AdmissibleExecution limits SP1Prime image source target [.syscall call])
      (rows : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize [.syscall call] = some rows),
      ∀ (limit : ℕ) (data : ProverData SP1Field),
        let rom := MixedProgramFetches.table run routed data
        let weights := (rom.interactionsWith programChannel.toRaw).map Interaction.signedMult
        (∃ t : Table SP1Field, t.component = WeightedCounter.component (p := SP1Prime) "events" limit ∧ t.Constraints ∧
          LogUpBalanced (weights.map (WeightedCounter.occurrence "events" .push) ++
            t.interactionsWith (WeightedCounter.channel SP1Field "events"))) ↔ 1 ≤ limit := by
  obtain ⟨image,src,dst,limits,_,call,_,_,released⟩ := SP1CleanTest.Core.ShardResources.one_hint_release
  have run := released.1.1
  obtain ⟨rows,routed,_⟩ := admissibleExecution_routeMixedRows run
  refine ⟨image,src,dst,limits,call,run,rows,routed,?_⟩
  intro limit data
  dsimp only
  rw [WeightedCounter.physical_iff (p := SP1Prime),MixedProgramFetches.event_weight]
  simp [show (1 : SP1Field).val = 1 by decide]

end SP1CleanTest.Alignment.EventBudget
