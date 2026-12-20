module

public import SP1Clean.Export.SpatialAllocationSoundness
public import SP1Clean.Semantics.Resources.HintQueueOccupancy
import SP1Clean.Export.NativeCumulativeSoundness

/-! # Remaining semantic peaks on the allocation-bounded spatial execution

The historical queue is constructed from the authenticated source and actual tape.
Checking its immutable nodes accounts for every intermediate live count and byte
sum, including when a later read removes the largest queue before the final cut.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard

/-- For the execution recovered from an accepting allocation-bounded verifier, the
full release contract is equivalent to the two computable live-queue ceilings and
the peak complete-boundary payload. The queue inventory is constructed by that tape. -/
theorem remaining_peaks (ctx : InstalledAssembly.Context) {header : SP1PublicIO (ZMod SP1Prime)} {heights : List ℕ}
    (accepts : (withAllocationLimit ctx).Statement .logUp header heights) :
    ∃ events final, ExecutionFacts ctx header events ∧
      HintQueue.storeAfter? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events
        (HintQueue.ofList ctx.source.host.io.hints) = some final ∧
      (ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ↔
        HintQueue.checkOccupancies ctx.limits final.1 = true ∧
        executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .boundaryBytes ≤
          ctx.limits.boundaryBytes) := by
  obtain ⟨events,facts,count,reads,writes,alloc⟩ := allocation_soundness ctx accepts
  have path := facts.executes.2
  obtain ⟨final,built,_,valid,_,_⟩ := HintQueue.storeAfter_of_path path
    (HintQueue.ofList_wellFormed _) (HintQueue.ofList_represents _)
  refine ⟨events,final,facts,built,?_⟩
  rw [HintQueue.checkOccupancies_iff valid,HintQueue.canonical_store_fits_iff path built,
    facts.readBounded_release_iff count reads]
  have source : HintQueue.QueueFits ctx.limits ctx.source.host.io.hints :=
    ⟨facts.resources.1.1 .liveHints,facts.resources.1.1 .liveHintBytes⟩
  constructor
  · intro used
    exact ⟨⟨source,used _ (by decide),used _ (by decide)⟩,used _ (by decide)⟩
  · rintro ⟨⟨_,numbers,bytes⟩,boundary⟩ k member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> assumption

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
