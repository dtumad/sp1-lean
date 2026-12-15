import SP1Clean.Export.BoundaryPayloadPartition
import SP1Clean.FormalModel.Contracts.StockCommitmentChain

/-! # Opening compiled native shards at the released Core commitment fields

The native header authenticates the immutable declaration banks even on an empty shard.
The Core verifier reads two rolling banks, initially zero. The adapter publishes the
authenticated words at the first executing shard. The caller supplies the other fields
of each named public record; this projection concerns the execution selector and commitments.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine FormalModel.Shard
open InstalledAssembly (Context LocalStatement Fp)
open FormalModel.StockCommitmentChain

/-- Take the execution bit from the physically checked native header. -/
def withExecutionBit (base : LocalStatement → SP1PublicValues Fp) (s : LocalStatement) : SP1PublicValues Fp :=
  { base s with is_execution_shard := s.header.is_execution_shard }

/-- Construct the rolling commitment fields of a native chain at any supplied Core record templates. -/
def coreCommitments (banks : CommitmentStatement) (shards : List LocalStatement)
    (base : LocalStatement → SP1PublicValues Fp) : List (SP1PublicValues Fp) :=
  attach banks false (shards.map (withExecutionBit base))

/-- Each published bank opens the corresponding submitted native header. In this construction
every execution shard has both banks available, including shards containing commitment calls. -/
structure CommitmentOpening (s : LocalStatement) (v : SP1PublicValues Fp) : Prop where
  selector : v.is_execution_shard = s.header.is_execution_shard
  execution : v.is_execution_shard = 1 → v.commit_syscall = 1 ∧ v.commit_deferred_syscall = 1
  publicDigest : v.commit_syscall = 1 → v.committed_value_digest.flatten = s.header.committed_value_digest
  deferredDigest : v.commit_deferred_syscall = 1 → v.deferred_proofs_digest = s.header.deferredProofsDigest

private theorem openings {image : ProgramImage} {banks : CommitmentStatement} {source target : ExecutionSnapshot}
    {shards : List LocalStatement} (accepted : AcceptedChain image banks source shards target)
    (base : LocalStatement → SP1PublicValues Fp) (seen : Bool) :
    List.Forall₂ CommitmentOpening shards (attach banks seen (shards.map (withExecutionBit base))) := by
  induction shards generalizing source seen with
  | nil => exact .nil
  | cons s rest ih =>
    obtain ⟨_, banksEq, _, raw, tail⟩ := accepted
    obtain ⟨_, facts, _⟩ := Payload.soundness s.context raw
    refine .cons ?_ (ih tail _)
    have pub : s.header.committed_value_digest = CommitmentBoundary.committed banks := by
      rw [facts.header_eq, ← banksEq]; rfl
    have defr : s.header.deferredProofsDigest = CommitmentBoundary.deferred banks := by
      rw [facts.header_eq, ← banksEq]; rfl
    cases seen <;> by_cases active : s.header.is_execution_shard = 1 <;>
      constructor <;> simp [write, withExecutionBit, state, initial, published, active, pub, defr, Vector.toChunks_flatten]

private theorem execution_bit {s : LocalStatement} {events : List ExecutionEvent}
    (facts : ExecutionFacts s.context s.header events) :
    s.header.is_execution_shard = if events.isEmpty then 0 else 1 := by
  rw [facts.header_eq]
  change (if s.context.source.clock = s.context.target.clock then (0 : Fp) else 1) = _
  cases events with
  | nil =>
    have same := congrArg ExecutionState.clock (ExecutionPath.nil_iff.mp facts.executes.2)
    change s.context.target.clock = s.context.source.clock at same
    simp [same]
  | cons e es =>
    have count := facts.count
    simp only [List.length_cons] at count
    have different : s.context.source.clock ≠ s.context.target.clock := by omega
    simp [different]

private theorem compiled_selectors {pieces : List (Context × List ExecutionEvent)} {shards : List LocalStatement}
    (made : Compiles pieces shards) (base : LocalStatement → SP1PublicValues Fp) :
    List.Forall₂ (fun (es : List ExecutionEvent) (v : SP1PublicValues Fp) =>
      v.is_execution_shard = if es.isEmpty then 0 else 1) (pieces.map Prod.snd) (shards.map (withExecutionBit base)) := by
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply made.2.imp
  intro piece s pair
  obtain ⟨ctxEq, w, _, head, _, checked⟩ := pair
  obtain ⟨fit, ok, paid, path⟩ := (checkExecution_iff piece.1 w piece.2).mp checked
  obtain ⟨es, facts, _⟩ := Payload.soundness piece.1 (heights := w.heights) ⟨fit, w, head, rfl, ok, paid⟩
  have eq := (facts.executes.2.deterministic_of_final_clock path rfl).1
  have bound : ExecutionFacts s.context s.header piece.2 := by rwa [ctxEq, ← eq]
  exact execution_bit bound

private theorem any_execution {tapes : List (List ExecutionEvent)} {records : List (SP1PublicValues Fp)}
    (paired : List.Forall₂ (fun (es : List ExecutionEvent) (v : SP1PublicValues Fp) =>
      v.is_execution_shard = if es.isEmpty then 0 else 1) tapes records) :
    (records.any fun v => v.is_execution_shard == 1) = !tapes.flatten.isEmpty := by
  induction paired with
  | nil => rfl
  | @cons es _ _ _ bit _ ih => cases es <;> simp [bit, ih]

private theorem join_slices (cuts : List Nat) (events : List ExecutionEvent) :
    (cuts.splitLengths events).flatten ++ events.drop cuts.sum = events := by
  induction cuts generalizing events with
  | nil => simp
  | cons n rest ih =>
    simp only [List.splitLengths_cons, List.flatten_cons, List.sum_cons, List.append_assoc]
    rw [← List.drop_drop, ih, List.take_append_drop]

/-- For any requested cuts, the computed native shards support a stream of Core commitment
records. Every published bank opens its native header. Scanning the submitted record fields
recovers the declared digests on nonempty executions; all-empty executions retain zero. -/
theorem compile_partition_commitments (ctx : Context) (events : List ExecutionEvent) (cuts : List Nat)
    (run : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (base : LocalStatement → SP1PublicValues Fp) :
    ∃ shards, compilePartition? ctx events cuts = some shards ∧
      AcceptedChain ctx.image ctx.commitments ctx.source shards ctx.target ∧
      (sp1Machine SP1Prime ctx.image).Trace ctx.source.realize events ctx.target.realize ∧
      let records := coreCommitments ctx.commitments shards base
      List.Forall₂ CommitmentOpening shards records ∧ (∀ v ∈ records, v.CommitTransitionValid) ∧
      scan initial records = some (state ctx.commitments (!events.isEmpty)) ∧
      check ctx.commitments (cuts.splitLengths events ++ [events.drop cuts.sum]) records = !events.isEmpty := by
  obtain ⟨pieces, shards, _, compiled, slices, _, made, accepted, trace⟩ := compile_partition ctx events cuts run preset
  have aligned := compiled_selectors made base
  have active := any_execution aligned
  have tape : (pieces.map Prod.snd).flatten = events := by
    rw [slices, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact join_slices cuts events
  rw [tape] at active
  refine ⟨shards, compiled, accepted, trace, openings accepted base false, attach_transitions _ false _, ?_, ?_⟩
  · change scan (state ctx.commitments false) _ = _
    rw [coreCommitments, scan_attach, Bool.false_or, active]
  · rw [← slices, coreCommitments, check, opens_attach, checksLocals_attach _ aligned, Bool.and_true, active, tape,
      decide_eq_true run.2, Bool.and_true]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
