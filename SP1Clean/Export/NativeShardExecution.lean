module

public import SP1Clean.Export.NativeShardProjection
public import SP1Clean.Export.NativeExecutionEndpoint

/-! # The complete native Sail/host path recovered from the 118-table public statement -/

public section

open Clean

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness HostHintReadCPU NativeCore
  FormalModel.Shard WriteObservationAssembly
variable {ctx : InstalledAssembly.Context}

/-- Each actual closed public statement determines a normally retiring trace between both
complete supplied endpoints, on the authentic chronological physical CPU carrier. The same
witness satisfies the public resource and immutable commitment boundary checks. -/
theorem execution_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (assembly ctx).Statement .logUp header heights) :
    ∃ (w : EnsembleWitness (withDeclarations ctx)) (valid : ctx.image.Valid)
      (c : GroundingCarrier (cpuBoundary (projectObserver w))) (paths : MemoryPaths),
      w.publicInput = header ∧ w.heights = heights ∧ NativeRealizedExecution (projectObserver w) valid c paths ctx.target.realize ∧
      CommitmentBoundary.Spec ctx.commitments header ∧ ResourceBoundary.Spec ctx.limits ctx.source ctx.target header := by
  obtain ⟨w,same,size,_,_,_,checked,fit,raw,declared,resources⟩ := observer_of_statement accepted
  obtain ⟨_,⟨_,v,c,_,paths,_,path,_⟩,_⟩ := native_execution_endpoint_of_open (projectObserver w) checked fit raw
  exact ⟨w,v,c,paths,same,size,path,declared,resources⟩

end SP1Clean.Export.NativeShard
