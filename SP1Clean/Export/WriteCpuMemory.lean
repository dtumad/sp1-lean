import SP1Clean.Export.WriteRealizedReplay
import SP1Clean.Soundness.HostHintReadGrounding

/-! # The eight-handler CPU's exact HINT_READ word accesses and address multiplicities -/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding WriteSourceRegistry HostHintReadCPU
private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State F}

/-- The CPU's physical supervisor underneath the installed verifier and Memory observers. -/
abbrev cpuBoundary (w : EnsembleWitness (assembly image source target final)) :=
  HostFinalMemory.baseWitness (HostObserved.baseWitness (supervisor (observed w)))

/-- The original instruction and system tables with their actual row arrays. -/
abbrev cpuCore (w : EnsembleWitness (assembly image source target final)) :=
  HostFinalMemory.coreWitness (HostObserved.baseWitness (supervisor (observed w)))

/-- Complete original HINT_READ word occurrences in the two physical transfer tables. -/
noncomputable def cpuWords (w : EnsembleWitness (assembly image source target final)) :=
  TransitionView.readIndexedActiveRows HintReadCoverage.variants HintReadCoverage.view (HostHintReadLocal.wordTables (hostWitness (supervisor (observed w))))

/-- Each grouped host word on a genuine CPU row comes from the original RAM circuit.
Its predecessor and pushed record use the exact input cut and cut plus one, respectively. -/
theorem ReplayInputs.word_touch {w : EnsembleWitness (assembly image source target final)} (funded : ReplayInputs w)
    (event : ExecutionRow SP1Prime) {r : HintReadCoverage.Row (p := SP1Prime)} (m : r ∈ wordsAt (cpuBoundary w).data (cpuWords w) event) :
    let cut := StateMsg.timeNat (event.edge (cpuBoundary w).data).1
    HostRamTouches.AccessFacts (HintReadCoverage.rowInput r).ram ∧ wordTime r = cut ∧ MemoryMsg.timeNat (touch r).2 = cut + 1 := by
  obtain ⟨live,sel⟩ := List.mem_filter.mp m
  have acc := word_access _ funded.checked funded.bytes r live
  have time := congrArg (fun pair : F × F => clkNat pair.1 pair.2) (of_decide_eq_true sel)
  change wordTime r = StateMsg.timeNat (event.edge (cpuBoundary w).data).1 at time
  exact ⟨acc,time,acc.time.trans (congrArg (·+1) time)⟩

private theorem group_sublist {A : Type*} {B : Type*} (f : A → List B) {a : A} {xs : List A} (m : a ∈ xs) :
    (f a).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact List.sublist_append_left _ _
    · exact (ih tail).trans (List.sublist_append_right _ _)

private theorem fiber_length {A : Type} {f : A → Nat} (xs : List A) {clock : Nat}
    (unique : (xs.map f).Nodup) (constant : ∀ x ∈ xs, f x = clock) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b xs =>
      have first := constant a List.mem_cons_self
      have second := constant b (List.mem_cons_of_mem _ List.mem_cons_self)
      exact False.elim ((List.nodup_cons.mp unique).1 (List.mem_cons.mpr (Or.inl (first.trans second.symm))))

private theorem pushRanks {xs : List (MemoryRecordChain.Pair SP1Prime)} {first last : Option (MemoryMsg F)}
    {seed : Option (BitVec 64)} {query : Nat → Word F → Prop} (h : CutHistory xs first last seed query) :
    (xs.map fun e => MemoryMsg.timeNat e.2).Nodup := by
  rcases h with ⟨_,_,rfl,_⟩ | ⟨_,_,_,_,_,_,all,_,order,_⟩
  · exact .nil
  · exact (all.map _).nodup_iff.mp (order.imp (fun h => ne_of_lt h))

private theorem same_push_fiber (all : List (MemoryRecordChain.Pair SP1Prime)) (loc : MemLoc)
    (unique : ((MemoryRecordChain.atLocation loc all).map fun e => MemoryMsg.timeNat e.2).Nodup)
    (touches : List (Touch SP1Prime)) (embedded : (touches.map fun t => (t.1.1,t.2)).Sublist all)
    (time : Nat) (same : ∀ t ∈ touches, MemoryMsg.timeNat t.2 = time) :
    (touches.filter (fun t => decide (MemoryMsg.locOf t.2 = loc))).length ≤ 1 := by
  have keep := embedded.filter (fun (e : MemoryRecordChain.Pair SP1Prime) => decide (MemoryMsg.locOf e.2 = loc))
  have sub := keep.map (fun t => MemoryMsg.timeNat t.2)
  have uniq := unique.sublist sub
  simp only [List.filter_map,List.map_map,Function.comp_def] at uniq
  apply fiber_length _ uniq (clock := time)
  exact fun t m => same t (List.mem_filter.mp m).1

/-- At most one physical HINT_READ word on the CPU row writes any given 8-byte RAM
cell. This follows from strict advancement of the complete original Memory history. -/
theorem native_word_fiber {w : EnsembleWitness (assembly image source target final)} (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) (event : ExecutionRow SP1Prime) (m : event ∈ LocalCore.executionRows (cpuCore w)) (loc : MemLoc) :
    (((wordsAt (cpuBoundary w).data (cpuWords w) event).map touch).filter (fun t => decide (MemoryMsg.locOf t.2 = loc))).length ≤ 1 := by
  obtain ⟨aligned,_,all⟩ := native_cut_histories w ok fit raw
  let toPair (t : Touch SP1Prime) : MemoryRecordChain.Pair SP1Prime := (t.1.1,t.2)
  let inputs := wordsAt (cpuBoundary w).data (cpuWords w) event
  have addrs := group_sublist (wordsAt (cpuBoundary w).data (cpuWords w)) m
  have before : (inputs.map touch).Sublist ((aligned.flatMap rowTouches) ++ ((LocalCore.executionRows (cpuCore w)).flatMap
      (wordsAt (cpuBoundary w).data (cpuWords w))).map touch) := (addrs.map touch).trans (List.sublist_append_right _ _)
  have embedded : ((inputs.map touch).map toPair).Sublist (replayEntries w aligned) := (before.map toPair).trans (List.sublist_append_left _ _)
  have hist := all loc
  apply same_push_fiber (replayEntries w aligned) loc (pushRanks hist) (inputs.map touch) embedded
    (StateMsg.timeNat (event.edge (cpuBoundary w).data).1 + 1)
  intro t member
  obtain ⟨r,found,rfl⟩ := List.mem_map.mp member
  exact ((native_replay_inputs w ok fit raw).word_touch event found).2.2

end SP1Clean.Export.WriteObservationAssembly
