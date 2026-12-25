module

public import SP1Clean.FormalModel.Contracts.CommitmentBoundary
public import SP1Clean.FormalModel.Contracts.CoreProofValues
import SP1ToMathlib.ListStateTraversal

/-! # Commitment fields of the released Core shard verifier

The digest loop in SP1 v6.10.0, `crates/prover/src/verify.rs`, starts with four zero
values and compares all four before every update. It requires both final flags to be one.
The public-values AIR separately enforces the local `CommitTransitionValid` laws.
-/

public section

namespace SP1Clean.FormalModel.StockCommitmentChain
open Semantics
variable {p : Nat}

/-- The two running digest banks and their corresponding field-valued flags. Keeping raw
field values here preserves exactly what the Core verifier compares on submitted records. -/
structure State (p : Nat) where
  /-- Eight public-output words, each encoded as four little-endian bytes. -/
  publicDigest : Vector (SP1Word32 (ZMod p)) 8
  /-- Eight field elements committing to deferred proofs. -/
  deferredDigest : Vector (ZMod p) 8
  /-- Rolling public-output commitment flag as supplied by the shard. -/
  publicFlag : ZMod p
  /-- Rolling deferred-proof commitment flag as supplied by the shard. -/
  deferredFlag : ZMod p
deriving DecidableEq

/-- The initial accumulator of the Core verifier. -/
@[expose] def initial : State p := ⟨.replicate 8 (.replicate 4 0), .replicate 8 0, 0, 0⟩

/-- Both verifier-owned digest banks in the final, published state. -/
@[expose] def published [Fact p.Prime] (banks : CommitmentStatement) : State p :=
  ⟨(CommitmentBoundary.committed banks).toChunks 4, CommitmentBoundary.deferred banks, 1, 1⟩

/-- Read the incoming commitment fields without normalizing their submitted values. -/
@[expose] def previous (v : SP1PublicValues (ZMod p)) : State p :=
  ⟨v.prev_committed_value_digest, v.prev_deferred_proofs_digest, v.prev_commit_syscall, v.prev_commit_deferred_syscall⟩

/-- Read the outgoing commitment fields in the same representation. -/
@[expose] def current (v : SP1PublicValues (ZMod p)) : State p :=
  ⟨v.committed_value_digest, v.deferred_proofs_digest, v.commit_syscall, v.commit_deferred_syscall⟩

/-- Check every incoming record against the preceding outgoing record. -/
@[expose] def scan (start : State p) : List (SP1PublicValues (ZMod p)) → Option (State p)
  | [] => some start
  | v :: rest => if previous v = start then scan (current v) rest else none

/-- The commitment portion of the released Core verifier on arbitrary named public records. -/
@[expose] def accepts (records : List (SP1PublicValues (ZMod p))) : Bool :=
  (scan initial records).any fun final => final.publicFlag == 1 && final.deferredFlag == 1

/-- Relate the running loop to the initial boundary, all four links at each cut, and
the final outgoing state. This specification applies to arbitrary submitted field elements. -/
theorem scan_eq_some_iff (start final : State p) (records : List (SP1PublicValues (ZMod p))) :
    scan start records = some final ↔
      start :: records.map current = records.map previous ++ [final] := by
  induction records generalizing start with
  | nil => simp [scan]
  | cons v rest ih =>
    simp only [scan, List.map_cons, List.cons_append, List.cons.injEq]
    split
    next h => simp [h, ih]
    next h => simp [Ne.symm h]

/-- A complete stream has matching boundaries and two terminal flags equal to one. -/
theorem accepts_iff (records : List (SP1PublicValues (ZMod p))) :
    accepts records = true ↔ ∃ final : State p,
      (initial :: records.map current = records.map previous ++ [final]) ∧
      final.publicFlag = 1 ∧ final.deferredFlag = 1 := by
  simp only [← scan_eq_some_iff, accepts]
  cases h : scan initial records <;> simp

/-- When the AIR freezes an outgoing bank, every suffix with matching links carries that
same digest to its final record. The two banks can become final on different shards. -/
theorem frozen_banks {start final : State p} {records : List (SP1PublicValues (ZMod p))}
    (linked : scan start records = some final)
    (localSteps : ∀ v ∈ records, v.CommitTransitionValid) :
    (start.publicFlag = 1 → start.publicDigest = final.publicDigest) ∧
    (start.deferredFlag = 1 → start.deferredDigest = final.deferredDigest) := by
  induction records generalizing start with
  | nil => cases Option.some.inj linked; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons v rest ih =>
    simp only [scan] at linked
    split at linked
    next same =>
      subst start
      obtain ⟨pub, defr⟩ := localSteps v List.mem_cons_self
      obtain ⟨tailPub, tailDefr⟩ := ih linked (fun w hw => localSteps w (List.mem_cons_of_mem _ hw))
      exact ⟨fun flag => (pub.committedStable flag).trans (tailPub (pub.monotone flag)),
        fun flag => (defr.committedStable flag).trans (tailDefr (defr.monotone flag))⟩
    next => contradiction

/-- A stream of non-execution shards cannot finalize a Core commitment, even if arbitrary
raw public fields are submitted. Each local AIR transition must carry both flags and digests. -/
theorem rejects_inactive [Fact p.Prime] (records : List (SP1PublicValues (ZMod p)))
    (inactive : ∀ v ∈ records, v.is_execution_shard = 0 ∧ v.CommitTransitionValid) :
    accepts records = false := by
  have carried (start final : State p) (linked : scan start records = some final) : start = final := by
    induction records generalizing start with
    | nil => exact Option.some.inj linked
    | cons v rest ih =>
      simp only [scan] at linked
      split at linked
      next same =>
        obtain ⟨off, pub, defr⟩ := inactive v List.mem_cons_self
        obtain ⟨pf, pd⟩ := pub.nonExecutionStable off
        obtain ⟨df, dd⟩ := defr.nonExecutionStable off
        have eq : previous v = current v := by simp [previous, current, pf, pd, df, dd]
        exact same.symm.trans (eq.trans (ih (fun w hw => inactive w (List.mem_cons_of_mem _ hw)) _ linked))
      next => contradiction
  cases h : scan initial records with
  | none => simp [accepts, h]
  | some final =>
    have eq := carried initial final h
    subst final
    rw [accepts, h]
    simp [initial]

/-- Bind the final values read by the Core digest loop to an external commitment statement.
Each intermediate record is read as supplied, including flags that rise at different times. -/
@[expose] def opens [Fact p.Prime] (banks : CommitmentStatement) (records : List (SP1PublicValues (ZMod p))) : Bool :=
  decide (scan initial records = some (published banks))

/-- A successful opening includes both of the Core loop's final flag checks. -/
theorem accepts_of_opens [Fact p.Prime] {banks : CommitmentStatement} {records : List (SP1PublicValues (ZMod p))}
    (opened : opens banks records = true) : accepts records = true := by
  have linked := of_decide_eq_true opened
  rw [accepts, linked]
  simp [published]

private theorem scan_append (start : State p) (left right : List (SP1PublicValues (ZMod p))) :
    scan start (left ++ right) = (scan start left).bind (fun mid => scan mid right) := by
  induction left generalizing start with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.cons_append, scan]
    split <;> simp [ih]

/-- On an arbitrary submitted stream, each set flag authenticates that bank against the
external statement at that shard, independently of the other flag's publication schedule. -/
theorem opened_banks_at [Fact p.Prime] {banks : CommitmentStatement}
    {pre post : List (SP1PublicValues (ZMod p))} {v : SP1PublicValues (ZMod p)}
    (opened : opens banks (pre ++ v :: post) = true)
    (steps : ∀ w ∈ post, w.CommitTransitionValid) :
    (v.commit_syscall = 1 → v.committed_value_digest.flatten = CommitmentBoundary.committed banks) ∧
    (v.commit_deferred_syscall = 1 → v.deferred_proofs_digest = CommitmentBoundary.deferred banks) := by
  have linked := of_decide_eq_true opened
  rw [scan_append] at linked
  obtain ⟨mid, _, tail⟩ := Option.bind_eq_some_iff.mp linked
  simp only [scan] at tail
  split at tail
  next =>
    obtain ⟨pub, defr⟩ := frozen_banks tail steps
    refine ⟨fun h => ?_, defr⟩
    exact (congrArg Vector.flatten (pub h)).trans (Vector.toChunks_flatten ..)
  next => contradiction

/-- Fill exactly the eight commitment fields in a named record. -/
@[expose] def write (v : SP1PublicValues (ZMod p)) (before after : State p) : SP1PublicValues (ZMod p) :=
  { v with prev_committed_value_digest := before.publicDigest, prev_deferred_proofs_digest := before.deferredDigest,
           prev_commit_syscall := before.publicFlag, prev_commit_deferred_syscall := before.deferredFlag,
           committed_value_digest := after.publicDigest, deferred_proofs_digest := after.deferredDigest,
           commit_syscall := after.publicFlag, commit_deferred_syscall := after.deferredFlag }

/-- Decide whether every field element of the digest is zero. -/
scoped instance {n : Nat} (xs : Vector (ZMod p) n) : Decidable (SP1VectorZero xs) := by
  unfold SP1VectorZero
  infer_instance

/-- Decide whether the eight public digest words are all zero. -/
scoped instance (words : Vector (SP1Word32 (ZMod p)) 8) : Decidable (SP1WordDigestZero words) := by
  unfold SP1WordDigestZero
  infer_instance

/-- Check the four public digest transition conditions. -/
scoped instance (v : SP1PublicValues (ZMod p)) : Decidable v.PublicCommitTransitionValid :=
  decidable_of_iff _ (Iff.symm (Iff.intro
    (fun t : v.PublicCommitTransitionValid =>
      And.intro t.monotone (And.intro t.nonExecutionStable (And.intro t.nonzeroDigestStable t.committedStable)))
    (fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩)))

/-- Check the four deferred digest transition conditions. -/
scoped instance (v : SP1PublicValues (ZMod p)) : Decidable v.DeferredCommitTransitionValid :=
  decidable_of_iff _ (Iff.symm (Iff.intro
    (fun t : v.DeferredCommitTransitionValid =>
      And.intro t.monotone (And.intro t.nonExecutionStable (And.intro t.nonzeroDigestStable t.committedStable)))
    (fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩)))

/-- Check both digest transitions on the same pair of shard boundaries. -/
scoped instance (v : SP1PublicValues (ZMod p)) : Decidable v.CommitTransitionValid :=
  decidable_of_iff (v.PublicCommitTransitionValid ∧ v.DeferredCommitTransitionValid)
    ⟨fun ⟨a,b⟩ => ⟨a,b⟩, fun t => ⟨t.publicCommit,t.deferredCommit⟩⟩

/-- A real declaration requires its local flag. An ordinary event and unrelated calls add
no requirement. A set flag by itself supplies no event. -/
@[expose] def declarationFlags (v : SP1PublicValues (ZMod p)) : Machine.ExecutionEvent → Bool
  | .ordinary => true
  | .syscall e => (e.rawCode != SyscallKind.commit.code || v.commit_syscall == 1) &&
      (e.rawCode != SyscallKind.commitDeferred.code || v.commit_deferred_syscall == 1)

/-- Match this record to its exact native tape and check the commitment transitions and
Boolean flags of the public-values AIR. -/
@[expose] def checksLocal (events : List Machine.ExecutionEvent) (v : SP1PublicValues (ZMod p)) : Bool :=
  v.is_execution_shard == (if events.isEmpty then 0 else 1) &&
    [v.prev_commit_syscall, v.commit_syscall, v.prev_commit_deferred_syscall, v.commit_deferred_syscall].all
      (fun f => f == 0 || f == 1) &&
    decide v.CommitTransitionValid && events.all (declarationFlags v)

/-- Match the exact number and order of supplied tapes and records. -/
@[expose] def checksLocals : List (List Machine.ExecutionEvent) → List (SP1PublicValues (ZMod p)) → Bool
  | [], [] => true
  | es :: tapes, v :: records => checksLocal es v && checksLocals tapes records
  | _, _ => false

/-- Check a submitted stream against the immutable native banks and exact per-shard event tapes. -/
@[expose] def check [Fact p.Prime] (banks : CommitmentStatement) (tapes : List (List Machine.ExecutionEvent))
    (records : List (SP1PublicValues (ZMod p))) : Bool :=
  opens banks records && checksLocals tapes records && decide (banks.WellFormed p ∧ banks.Matches tapes.flatten)

/-- Each actual declaration in a checked record uses a locally published bank. -/
theorem checksLocal_flags {es : List Machine.ExecutionEvent} {v : SP1PublicValues (ZMod p)} (ok : checksLocal es v = true) :
    v.CommitTransitionValid ∧ ∀ e ∈ es, declarationFlags v e = true := by
  simp only [checksLocal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.2, ok.2⟩

/-- A successful check gives an exact one-to-one matching and the released verifier's
digest-loop acceptance on the actual supplied records. -/
theorem check_iff [Fact p.Prime] (banks : CommitmentStatement) (tapes : List (List Machine.ExecutionEvent))
    (records : List (SP1PublicValues (ZMod p))) :
    check banks tapes records = true ↔ (scan initial records = some (published banks) ∧
      List.Forall₂ (fun es v => checksLocal es v = true) tapes records) ∧
      banks.WellFormed p ∧ banks.Matches tapes.flatten := by
  have locals : checksLocals tapes records = true ↔ List.Forall₂ (fun es v => checksLocal es v = true) tapes records := by
    induction tapes generalizing records with
    | nil => cases records <;> simp [checksLocals]
    | cons es rest ih => cases records <;> simp [checksLocals, ih]
  simp [check, opens, locals]

/-- Read the bank authenticated at any shard of an externally submitted, checked stream.
The checker establishes the local AIR transitions needed by the suffix argument. -/
theorem checked_banks_at [Fact p.Prime] {banks : CommitmentStatement} {tapes : List (List Machine.ExecutionEvent)}
    {pre post : List (SP1PublicValues (ZMod p))} {v : SP1PublicValues (ZMod p)}
    (checked : check banks tapes (pre ++ v :: post) = true) :
    (v.commit_syscall = 1 → v.committed_value_digest.flatten = CommitmentBoundary.committed banks) ∧
    (v.commit_deferred_syscall = 1 → v.deferred_proofs_digest = CommitmentBoundary.deferred banks) := by
  obtain ⟨⟨bound, pairs⟩, _⟩ := (check_iff ..).mp checked
  apply opened_banks_at (decide_eq_true bound)
  have valid {xs : List (List Machine.ExecutionEvent)} {rs : List (SP1PublicValues (ZMod p))}
      (paired : List.Forall₂ (fun es r => checksLocal es r = true) xs rs) : ∀ r ∈ rs, r.CommitTransitionValid := by
    induction paired with
    | nil => simp
    | cons ok _ ih =>
      intro r member
      rcases List.mem_cons.mp member with rfl | later
      · exact (checksLocal_flags ok).1
      · exact ih r later
  exact fun w member => valid pairs w (List.mem_append_right _ (List.mem_cons_of_mem _ member))

/-- Read submitted Core proof field arrays using the verifier's layout and check their
commitment projection against exact native tapes. A malformed allocation fails decoding. -/
@[expose] def checkProofValues [Fact p.Prime] (layout : SP1PublicValuesLayout) (banks : CommitmentStatement)
    (tapes : List (List Machine.ExecutionEvent)) (raw : List (Array (ZMod p))) : Bool :=
  (raw.mapM (SP1PublicValues.decode? layout)).any (check banks tapes)

/-- A successful wire opening supplies the actual decoded records, all rolling links and
local constraints, and canonical agreement of all native declaration operands. -/
theorem checkProofValues_iff [Fact p.Prime] (layout : SP1PublicValuesLayout) (banks : CommitmentStatement)
    (tapes : List (List Machine.ExecutionEvent)) (raw : List (Array (ZMod p))) :
    checkProofValues layout banks tapes raw = true ↔ ∃ records,
      raw.mapM (SP1PublicValues.decode? layout) = some records ∧
      (scan initial records = some (published banks) ∧ List.Forall₂ (fun es v => checksLocal es v = true) tapes records) ∧
      banks.WellFormed p ∧ banks.Matches tapes.flatten := by
  simp only [← check_iff, checkProofValues]
  cases raw.mapM (SP1PublicValues.decode? layout) <;> simp

section Construction
variable [Fact p.Prime] (banks : CommitmentStatement)

/-- Before the first execution shard both banks are zero. Once published they stay fixed. -/
@[expose] def state (active : Bool) : State p := if active then published banks else initial

/-- A witness for the commitment fields of an ordered stream. The first execution shard
publishes both complete banks. Inactive records on either side carry their incoming values.
The release permits other publication schedules, which `scan` can also consume. -/
@[expose] def attach (seen : Bool) : List (SP1PublicValues (ZMod p)) → List (SP1PublicValues (ZMod p))
  | [] => []
  | v :: rest =>
    let next := seen || v.is_execution_shard == 1
    write v (state banks seen) (state banks next) :: attach next rest

/-- The scanner recovers the published banks precisely when an execution shard has appeared. -/
theorem scan_attach (seen : Bool) (records : List (SP1PublicValues (ZMod p))) :
    scan (state banks seen) (attach banks seen records) =
      some (state banks (seen || records.any fun v => v.is_execution_shard == 1)) := by
  induction records generalizing seen with
  | nil => simp [scan, attach]
  | cons v rest ih =>
    simp only [attach, scan, previous, current, write, ↓reduceIte, ih, List.any_cons, Bool.or_assoc]

/-- The constructed stream satisfies the intra-shard commitment transitions of the public-values AIR. -/
theorem attach_transitions (seen : Bool) (records : List (SP1PublicValues (ZMod p))) :
    ∀ v ∈ attach banks seen records, v.CommitTransitionValid := by
  induction records generalizing seen with
  | nil => simp [attach]
  | cons v rest ih =>
    intro record member
    rcases List.mem_cons.mp member with rfl | later
    · cases seen <;> by_cases active : v.is_execution_shard = 1 <;>
        constructor <;> constructor <;>
        simp_all [write, state, initial, published, SP1WordDigestZero, SP1VectorZero]
    · exact ih _ _ later

/-- Finalization of this witness succeeds precisely when the stream has an execution shard. -/
theorem accepts_attach (records : List (SP1PublicValues (ZMod p))) :
    accepts (attach banks false records) = records.any fun v => v.is_execution_shard == 1 := by
  unfold accepts
  rw [show (initial : State p) = state banks false from rfl, scan_attach]
  cases records.any (fun v => v.is_execution_shard == 1) <;> simp [state, published, initial]

/-- Constructed records open the externally claimed banks on exactly the same nonempty
execution streams that pass the released finalization checks. -/
theorem opens_attach (records : List (SP1PublicValues (ZMod p))) :
    opens banks (attach banks false records) = records.any fun v => v.is_execution_shard == 1 := by
  unfold opens
  rw [show (initial : State p) = state banks false from rfl, scan_attach]
  cases records.any (fun v => v.is_execution_shard == 1)
  · apply decide_eq_false
    intro eq
    have flags := congrArg State.publicFlag (Option.some.inj eq)
    exact zero_ne_one (α := ZMod p) flags
  · exact decide_eq_true rfl

private theorem all_declarations {v : SP1PublicValues (ZMod p)} (es : List Machine.ExecutionEvent)
    (pub : v.commit_syscall = 1) (defr : v.commit_deferred_syscall = 1) :
    es.all (declarationFlags v) = true := by
  apply List.all_eq_true.mpr
  intro e _
  cases e <;> simp [declarationFlags, pub, defr]

/-- Supply the exact tapes of the native shards to the local commitment checker. Every
actual declaration sees its flag and the corresponding published bank. -/
theorem checksLocals_attach {tapes : List (List Machine.ExecutionEvent)} {records : List (SP1PublicValues (ZMod p))}
    (aligned : List.Forall₂ (fun (es : List Machine.ExecutionEvent) (v : SP1PublicValues (ZMod p)) =>
      v.is_execution_shard = if es.isEmpty then 0 else 1) tapes records)
    (seen : Bool) : checksLocals tapes (attach banks seen records) = true := by
  induction aligned generalizing seen with
  | nil => rfl
  | @cons es v _ rest bit _ ih =>
    change (checksLocal es _ && checksLocals _ _) = true
    rw [Bool.and_eq_true]
    refine ⟨?_, ih _⟩
    have valid := attach_transitions banks seen (v :: rest) _ List.mem_cons_self
    unfold checksLocal
    rw [decide_eq_true valid]
    cases es with
    | nil => cases seen <;> simp_all [write, state, initial, published]
    | cons e tail =>
      have active : v.is_execution_shard = 1 := bit
      have fired : ∀ b : Bool, (b || (v.is_execution_shard == 1)) = true := by simp [active]
      simp only [fired, state, ↓reduceIte]
      rw [all_declarations _ (by rfl) (by rfl)]
      cases seen <;> simp [write, published, initial, active]

end Construction
end SP1Clean.FormalModel.StockCommitmentChain

namespace SP1Clean

open FormalModel.StockCommitmentChain

/-- Once the rolling COMMIT flag is set, ledger continuity and the public-values AIR transition
laws force that shard's committed digest to equal the terminal digest.  This theorem uses no
converse from a flag to syscall-row existence. -/
theorem SP1PublicValues.committedDigest_eq_last_of_flag {p : ℕ}
    {first : SP1PublicValues (ZMod p)} {rest : List (SP1PublicValues (ZMod p))}
    {final : SP1PublicValues (ZMod p)}
    (last : (first :: rest).getLast? = some final)
    (continuous : LedgerContinuous (first :: rest))
    (transitions : ∀ publicValues ∈ first :: rest,
      publicValues.CommitTransitionValid)
    (committed : first.commit_syscall = 1) :
    first.committed_value_digest = final.committed_value_digest := by
  have links : (first :: rest).IsChain (fun a b => current a = previous b) := by
    apply List.IsChain.imp _ continuous
    intro a b edge
    obtain ⟨digest, deferred, -, -, -, -, -, -, -, flag, deferredFlag, -⟩ := edge
    simp only [current, previous, State.mk.injEq]
    exact ⟨digest, deferred, flag, deferredFlag⟩
  have linked : scan (previous first) (first :: rest) = some (current final) := by
    rw [scan_eq_some_iff, List.cons_map_eq_map_append_singleton_iff last]
    exact ⟨rfl, links, rfl⟩
  rw [scan, ite_eq_left rfl] at linked
  exact (frozen_banks linked (fun v hv => transitions v (List.mem_cons_of_mem _ hv))).1 committed

end SP1Clean
