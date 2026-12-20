module

public import SP1Clean.Export.BoundaryPayloadChainCompleteness
import SP1Clean.Proofs.Completeness.ShardCut
public import Mathlib.Data.List.SplitLengths

/-! # Compiling a partition of one admitted execution

The caller supplies the lengths of successive prefixes. Sparse replay derives each complete
boundary. The final shard takes the remaining events. Zero lengths and cuts at or beyond
the end produce valid empty shards at their actual boundary.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics FormalModel.Shard Machine
open InstalledAssembly (Context LocalStatement)

/-- Replay each requested prefix to construct adjacent local contexts over the original image,
resource limits and commitment statement. -/
@[expose] def partition? (ctx : Context) (events : List ExecutionEvent) : List Nat → Option (List (Context × List ExecutionEvent))
  | [] => some [(ctx,events)]
  | length :: rest => do
    let middle ← ExecutionSnapshot.replayNative? (policy SP1Prime ctx.image) ctx.image.program ctx.source (events.take length)
    let tail ← partition? {ctx with source := middle} (events.drop length) rest
    return ({ctx with target := middle},events.take length) :: tail

/-- Each successful partition contains exactly the requested tape slices in order, followed
by the unconsumed suffix. This also describes a partition before checking admission. -/
theorem partition_tapes {ctx : Context} {events : List ExecutionEvent} {lengths : List Nat} {pieces}
    (formed : partition? ctx events lengths = some pieces) :
    pieces.map Prod.snd = lengths.splitLengths events ++ [events.drop lengths.sum] := by
  induction lengths generalizing ctx events pieces with
  | nil =>
    cases Option.some.inj formed
    simp
  | cons length rest ih =>
    obtain ⟨middle,_,continued⟩ := Option.bind_eq_some_iff.mp formed
    obtain ⟨tail,built,out⟩ := Option.bind_eq_some_iff.mp continued
    cases Option.some.inj out
    simp [ih built,List.drop_drop]

/-- Compile the public header and heights of each shard at the boundaries found by sparse replay. -/
@[expose] def compilePartition? (ctx : Context) (events : List ExecutionEvent) (lengths : List Nat) : Option (List LocalStatement) :=
  (partition? ctx events lengths).bind (List.mapM compileLocal?)

/-- The constructed segments jointly cover the original tape and inherit its public
limits. Each local release execution starts at the preceding realized boundary. -/
theorem partition_admitted (ctx : Context) (events : List ExecutionEvent) (lengths : List Nat)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events) :
    ∃ pieces, partition? ctx events lengths = some pieces ∧ pieces.flatMap Prod.snd = events ∧
      pieces.length = lengths.length + 1 ∧ (∀ piece ∈ pieces, piece.1.limits = ctx.limits) ∧
      AdmittedChain ctx.image ctx.commitments ctx.source pieces ctx.target := by
  induction lengths generalizing ctx events with
  | nil =>
    exact ⟨[(ctx,events)],rfl,List.append_nil _,rfl,fun _ h => List.mem_singleton.mp h ▸ rfl,
      rfl,rfl,(ExecutionSnapshot.equivalent_iff ..).mpr rfl,run,(ExecutionSnapshot.equivalent_iff ..).mpr rfl⟩
  | cons length rest ih =>
    obtain ⟨middle,replayed,left,right⟩ := TraceGen.SparseTape.split_release run length
    let first : Context × List ExecutionEvent := ({ctx with target := middle},events.take length)
    obtain ⟨tail,built,tape,size,limits,chain⟩ := ih {ctx with source := middle} (events.drop length) right
    refine ⟨first :: tail,by simp [partition?,replayed,built,first],?_,?_,?_,?_⟩
    · simp only [List.flatMap_cons,tape,first,List.take_append_drop]
    · simp only [List.length_cons,size]
    · intro piece hp
      rcases List.mem_cons.mp hp with rfl | ht
      · rfl
      · exact limits piece ht
    · exact ⟨rfl,rfl,(ExecutionSnapshot.equivalent_iff ..).mpr rfl,left,chain⟩

/-- A single admitted release tape compiles at arbitrary successive cuts. Each piece has a
checked compiler witness, its own installed heights and its actual public header. The resulting
raw-accepted chain realizes the original event list in the PolyFun machine. -/
theorem compile_partition (ctx : Context) (events : List ExecutionEvent) (lengths : List Nat)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ pieces shards, partition? ctx events lengths = some pieces ∧ compilePartition? ctx events lengths = some shards ∧
      pieces.map Prod.snd = lengths.splitLengths events ++ [events.drop lengths.sum] ∧
      shards.length = lengths.length + 1 ∧ Compiles pieces shards ∧
      AcceptedChain ctx.image ctx.commitments ctx.source shards ctx.target ∧
      (sp1Machine SP1Prime ctx.image).Trace ctx.source.realize events ctx.target.realize := by
  obtain ⟨pieces,built,tape,size,limits,chain⟩ := partition_admitted ctx events lengths run
  obtain ⟨shards,compiled,accepted,trace⟩ := chain.complete (fun piece hp => limits piece hp ▸ preset)
  exact ⟨pieces, shards, built,
    by simpa only [compilePartition?, built, Option.bind_some] using compiled.mapM_eq_some,
    partition_tapes built, (List.Forall₂.length_eq compiled).symm.trans size, compiled, accepted, tape ▸ trace⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
