module

public import SP1Clean.Export.NativeExecutionPath
public import SP1Clean.Proofs.Completeness.MemoryPayload
import SP1Clean.Semantics.Execution.ExecutionMemory

/-! # Live RAM bytes at cuts of the physical Memory histories

Every linked record released at or before a cut changes the live byte count by the
difference of its successor and predecessor word counts. Grouping these changes by
the actual Memory location identifies their sum with the reached Sail state's support.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore HostHintReadCPU Machine
open TraceGen.MemoryHistoryAccess
variable {p : ℕ} [NeZero p]

private def delta {A : Type} (time : A → ℕ) (value : A → ℤ) (cut : ℕ) (e : A × A) : ℤ :=
  if time e.2 ≤ cut then value e.2 - value e.1 else 0

/-- Signed word change at a physical cut. The destination timestamp starts the new version. -/
def wordChangeAt (cut : ℕ) (pair : MemoryRecordChain.Pair p) : ℤ :=
  delta MemoryMsg.timeNat (fun m => (liveOctets m.value.toBitVec64 : ℤ)) cut pair

@[simp] theorem wordChangeAt_eq (cut : ℕ) (pair : MemoryRecordChain.Pair p) : wordChangeAt cut pair =
    if MemoryMsg.timeNat pair.2 ≤ cut then (liveOctets pair.2.value.toBitVec64 : ℤ) - liveOctets pair.1.value.toBitVec64 else 0 := by rfl

private theorem chain_step (old new final : ℤ) : new - old + (final - new) = final - old := by omega

private theorem walk_sum {A : Type} (time : A → ℕ) (value : A → BitVec 64) (weight : BitVec 64 → ℤ)
    (access : A × A → TraceGen.MemoryHistoryAccess) (current : ∀ e, (access e).current = time e.2)
    (pushed : ∀ e, (access e).pushed = value e.2) {first last : A} {path : List (A × A)}
    (walk : Multiset.Walk.IsWalk id first last path) (order : (path.map (fun e => time e.2)).Pairwise (· < ·)) (cut : ℕ) :
    (path.map (delta time (weight ∘ value) cut)).sum =
      weight (heldAt (value first) cut (path.map access)) - weight (value first) := by
  induction path generalizing first with
  | nil => exact (sub_self _).symm
  | cons head tail ih =>
    have linked : head.1 = first ∧ Multiset.Walk.IsWalk id head.2 last tail := walk
    have after := (List.pairwise_cons.mp order).1
    rw [← linked.1]
    simp only [List.map_cons,List.sum_cons,heldAt,current,pushed]
    by_cases early : cut < time head.2
    · have zero : (tail.map (delta time (weight ∘ value) cut)).sum = 0 := by
        apply List.sum_eq_zero
        intro x member
        obtain ⟨edge, inside, rfl⟩ := List.mem_map.mp member
        have late := early.trans (after _ (List.mem_map_of_mem inside))
        exact ite_eq_right (Nat.not_le_of_lt late)
      rw [delta, ite_eq_right (Nat.not_le_of_lt early), zero, ite_eq_left early, zero_add, sub_self]
    · rw [delta, ite_eq_left (Nat.le_of_not_gt early), ite_eq_right early, ih linked.2 (List.pairwise_cons.mp order).2]
      exact chain_step _ _ _

/-- All physical pairs selected for one location account for its live-byte change,
including a location absent from both frontiers and any value-preserving refreshes. -/
theorem FrontierPath.word_change {path : List (MemoryRecordChain.Pair SP1Prime)} {first last : Option (MemoryMsg SP1Field)}
    {seed : Option (BitVec 64)} (history : FrontierPath path first last seed) (cut : ℕ) :
    (path.map (wordChangeAt cut)).sum =
      (liveOctets ((seed.map fun word => heldAt word cut (path.map ofRecords)).getD 0) : ℤ) -
        liveOctets (seed.getD 0) := by
  rcases history with ⟨_,_,rfl⟩ | ⟨first,_,_,_,rfl,walk,order⟩
  · cases seed <;> simp [heldAt]
  · exact walk_sum MemoryMsg.timeNat (fun m => m.value.toBitVec64) (fun v => (liveOctets v : ℤ)) ofRecords
      (fun _ => rfl) (fun _ => rfl) walk order cut

/-- Restrict a physical edge to represented RAM. A register or out-of-window cell
contributes zero to the Sail RAM support. -/
@[expose] def ramChangeAt (cut : ℕ) (edge : MemoryRecordChain.Pair p) : ℤ :=
  match MemoryMsg.locOf edge.2 with
  | .reg _ => 0
  | .ram cell => if cell.toNat < 2^45 then wordChangeAt cut edge else 0

private theorem split_records {A : Type} [DecidableEq A] {B : Type} (site : B → A)
    (key : ℕ → A) (domain : Finset ℕ) (weight : B → ℤ) (cost : B → ℤ)
    (single : ∀ e, cost e = ∑ i ∈ domain, if site e = key i then weight e else 0)
    (edges : List B) :
    (edges.map cost).sum = ∑ i ∈ domain, ((edges.filter (fun e => site e = key i)).map weight).sum := by
  classical
  induction edges with
  | nil => simp only [List.map_nil, List.filter_nil, List.sum_nil, Finset.sum_const_zero]
  | cons e tail ih =>
    have one (i : ℕ) : (((e :: tail).filter fun row => site row = key i).map weight).sum =
          (if site e = key i then weight e else 0) + ((tail.filter fun row => site row = key i).map weight).sum := by
      by_cases h : site e = key i <;> simp [h]
    simp only [List.map_cons, List.sum_cons, one, Finset.sum_add_distrib, ih, single e]

private theorem partition (cut : ℕ) (edges : List (MemoryRecordChain.Pair p)) :
    (edges.map (ramChangeAt cut)).sum =
      ∑ i ∈ Finset.range (2^45),
        ((MemoryRecordChain.atLocation (.ram (BitVec.ofNat 61 i)) edges).map (wordChangeAt cut)).sum := by
  apply split_records (fun e : MemoryRecordChain.Pair p => MemoryMsg.locOf e.2) (fun i => .ram (BitVec.ofNat 61 i)) _ _ _
  intro e
  cases loc : MemoryMsg.locOf e.2 with
  | reg r => simp only [ramChangeAt, loc, reduceCtorEq, ite_false, Finset.sum_const_zero]
  | ram cell =>
    have eqKey (i : ℕ) (bound : i ∈ Finset.range (2^45)) :
        (MemLoc.ram cell = .ram (BitVec.ofNat 61 i)) ↔ cell.toNat = i := by
      have small := Finset.mem_range.mp bound
      constructor
      · intro eq
        simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^61 by omega)] using congrArg BitVec.toNat (MemLoc.ram.inj eq)
      · rintro rfl
        simp
    rw [Finset.sum_congr rfl (fun i bound => if_congr (eqKey i bound) rfl rfl)]
    simp only [ramChangeAt, loc, Finset.sum_ite_eq, Finset.mem_range]

variable {image : ProgramImage} {source target : ExecutionSnapshot}
variable {w : EnsembleWitness (native image source target)}

/-- At every actual CPU cut, the change in the reached Sail memory support is the
sum of the original, repeated physical CPU, hint and refresh records through that cut. -/
theorem RealizedMemoryReplay.memory_support_at_cuts {valid : image.Valid}
    {c : GroundingCarrier (cpuBoundary w)} {paths : MemoryPaths} {last : ExecutionState}
    (replay : RealizedMemoryReplay w paths) (run : NativeRealizedExecution w valid c paths last)
    (funded : ReplayInputs w) :
    ∃ aligned, List.Forall₂ AlignedFacts aligned ((LocalCore.executionRows (cpuCore w)).map (ExecutionRow.facts (cpuBoundary w).data)) ∧
      ∀ n ≤ c.ordered.length, ∃ current, c.pairedTrajectory valid n = some current ∧
        ((replayEntries w aligned).map (ramChangeAt (c.timeline.start n))).sum =
          (current.memorySupport.card : ℤ) - source.realize.memorySupport.card := by
  obtain ⟨aligned, pairing, histories⟩ := replay
  refine ⟨aligned, pairing, ?_⟩
  intro n hn
  obtain ⟨current, reached, contents⟩ := run.cuts n hn
  refine ⟨current, reached, ?_⟩
  have incoming := (LocalCore.public_contract_of_byte (cpuCore w) funded.cpu.sourceChecks funded.cpu.verifierByte).2.1
  have present := run.path.memory_present_prefix valid (fun _ h => h) incoming.configured incoming.romLoaded reached
  rw [partition, memorySupport_eq_word_sum current present, memorySupport_eq_word_sum _ source.memory_present]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i inside
  let loc : MemLoc := .ram (BitVec.ofNat 61 i)
  have small := Finset.mem_range.mp inside
  have within : loc.busAddress < 2^48 := by
    simp only [loc, MemLoc.busAddress, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^61 by omega)]
    omega
  obtain ⟨perm, chain, _⟩ := histories loc
  have localChange := chain.word_change (c.timeline.start n)
  rw [← (perm.map (wordChangeAt _)).sum_eq]
  change _ = (liveOctets ((locContent current.sail loc).getD 0) : ℤ) - liveOctets ((locContent source.sail.realize loc).getD 0)
  rw [← contents loc within]
  exact localChange

end SP1Clean.Export.WriteObservationAssembly
