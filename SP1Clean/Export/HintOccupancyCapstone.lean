module

public import SP1Clean.Export.HintOccupancyObserver
import SP1Clean.Export.NativeCumulativeSoundness
import SP1Clean.Export.SpatialAllocationSoundness

/-! # Exact hint-resource soundness of the 125-table native shard

The signed physical ledgers force the two live hint peaks on the very same paired
CPU and host execution as the allocation, time and transfer limits. The outstanding
resource measure concerns the peak complete snapshot size.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard

/-- On the execution recovered from arbitrary raw acceptance, the only remaining resource
obligation for the full release statement is the public peak complete-boundary size. -/
theorem remaining_boundary (ctx : InstalledAssembly.Context) {header : SP1PublicIO (ZMod SP1Prime)} {heights : List ℕ}
    (accepts : (assembly ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧
      (ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ↔
        executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .boundaryBytes ≤ ctx.limits.boundaryBytes) := by
  obtain ⟨size,w,head,shape,checked,raw⟩ := accepts
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  obtain ⟨ok,room,paid⟩ := project_valid ctx w checked fit raw
  have headerEq := (project_header ctx w).trans head
  obtain ⟨events,facts,count,reads,writes,alloc,live⟩ := HostResources.allocation_witness ctx _ headerEq ok room paid
  have input : HintQueue.QueueFits ctx.limits ctx.source.host.io.hints :=
    ⟨facts.resources.1.1 .liveHints,facts.resources.1.1 .liveHintBytes⟩
  obtain ⟨peakCount,peakBytes⟩ := live (observer_fits ctx w checked fit raw input)
  refine ⟨events,facts,?_⟩
  rw [facts.readBounded_release_iff count reads]
  constructor
  · intro all
    exact all _ (by decide)
  · intro boundary k member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> assumption

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
