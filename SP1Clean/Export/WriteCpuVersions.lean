module

import SP1Clean.Export.WriteCpuGrounding
public import SP1Clean.Export.WriteReplayEffects
public import SP1Clean.Soundness.WriteObservationHistory
import SP1Clean.Export.WriteReplayWindows

/-! # Equality of timestamped physical replay and actual CPU prefix replay -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding HostHintReadCPU
open TraceGen.MemoryHistoryAccess (heldAt ofRecords)
open WriteObservationHistory (effectPush? carry wordAt)
private abbrev Pair := MemoryRecordChain.Pair SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
variable {w : EnsembleWitness (assembly image source target final)} {paths : MemoryPaths}

private theorem effect_index (timeline : Timeline) {j n : Nat} (loc : MemLoc)
    (starts : timeline.start n < timeline.start j + writeOffset loc)
    (ends : timeline.start j + writeOffset loc ≤ timeline.start (n+1)) : j = n := by
  have upper := writeOffset_le loc
  have positive : 0 < writeOffset loc := by cases loc <;> simp
  rcases lt_trichotomy j n with lt | eq | gt
  · have order := timeline.start_le_of_le (show j+1 ≤ n by omega)
    have gap := timeline.gap j
    omega
  · exact eq
  · have order := timeline.start_le_of_le (show n+1 ≤ j by omega)
    omega

private theorem changed_at (replay : RealizedMemoryReplay w paths) (h : ReplayInputs w)
    (c : GroundingCarrier (cpuBoundary w)) (i : Fin c.ordered.length) (loc : MemLoc) {e : Pair}
    (present : e ∈ paths loc) (changed : e.2.value ≠ e.1.value)
    (lo : c.timeline.start i.val < MemoryMsg.timeNat e.2) (hi : MemoryMsg.timeNat e.2 ≤ c.timeline.start (i.val+1)) :
    MemoryMsg.locOf e.2 = loc ∧ e.2 ∈ (eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[i.val]).memPushes ∧
      MemoryMsg.timeNat e.2 = c.timeline.start i.val + writeOffset loc := by
  obtain ⟨key,event,live,emitted,time⟩ := replay.changed_effect h present changed
  obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp (c.exhaustive.mem_iff.mpr live)
  have clock := native_carrier_clock c ⟨j,bound⟩
  change StateMsg.timeNat (c.ordered[j].edge _).1 = c.timeline.start j at clock
  rw [eq] at clock
  rw [clock,key] at time
  obtain rfl := effect_index c.timeline loc (time ▸ lo) (time ▸ hi)
  exact ⟨key,eq ▸ emitted,time⟩

private theorem absent_effect {row : RowFacts SP1Prime} {loc : MemLoc} (absent : effectPush? loc row = none)
    {msg : MemoryMsg SP1Field} (inside : msg ∈ row.memPushes) (key : MemoryMsg.locOf msg = loc)
    (time : MemoryMsg.timeNat msg = StateMsg.timeNat row.statePull + writeOffset loc) : False := by
  apply List.find?_eq_none.mp absent msg inside
  exact decide_eq_true ⟨key,time⟩

private theorem held_initial {xs : List Pair} {first last : MemoryMsg SP1Field} (walk : Multiset.Walk.IsWalk id first last xs)
    {t : Nat} (fixed : ∀ e ∈ xs, MemoryMsg.timeNat e.2 ≤ t → e.2.value = e.1.value) :
    heldAt first.value.toBitVec64 t (xs.map ofRecords) = first.value.toBitVec64 := by
  induction xs generalizing first with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨rfl,rest⟩ := walk
    change (if t < MemoryMsg.timeNat e.2 then e.1.value.toBitVec64 else heldAt e.2.value.toBitVec64 t _) = _
    split
    · rfl
    · rename_i after
      exact (ih rest (fun q m => fixed q (List.mem_cons_of_mem _ m))).trans
        (congrArg Word.toBitVec64 (fixed e List.mem_cons_self (Nat.le_of_not_gt after)))

private theorem initial_word (replay : RealizedMemoryReplay w paths) (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w))
    (loc : MemLoc) : paths.wordAt source loc (c.timeline.start 0) = locContent source.sail.realize loc := by
  have evidence := replay
  obtain ⟨_,_,all⟩ := evidence
  rcases (all loc).2.1 with ⟨_,_,empty⟩ | ⟨first,last,_,_,seed,walk,_⟩
  · simp only [MemoryPaths.wordAt,empty,List.map_nil,heldAt]
    cases locContent source.sail.realize loc <;> rfl
  · rw [MemoryPaths.wordAt,seed,Option.map_some,held_initial walk]
    intro e m before
    by_contra changed
    obtain ⟨_,event,live,_,time⟩ := replay.changed_effect h m changed
    obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp (c.exhaustive.mem_iff.mpr live)
    have clock := native_carrier_clock c ⟨j,bound⟩
    change StateMsg.timeNat (c.ordered[j].edge _).1 = c.timeline.start j at clock
    rw [eq] at clock
    have later := c.timeline.start_le_of_le (Nat.zero_le j)
    have positive : 0 < writeOffset (MemoryMsg.locOf e.2) := by cases MemoryMsg.locOf e.2 <;> simp
    omega

private theorem slot_word (replay : RealizedMemoryReplay w paths) (h : ReplayInputs w)
    (c : GroundingCarrier (cpuBoundary w)) (i : Fin c.ordered.length) (loc : MemLoc) :
    let row := eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[i.val]
    paths.wordAt source loc (c.timeline.start (i.val+1)) =
      match effectPush? loc row with
      | none => paths.wordAt source loc (c.timeline.start i.val)
      | some msg => some msg.value.toBitVec64 := by
  intro row
  have incoming := native_carrier_clock c i
  rw [ExecutionRow.edge_eq_facts] at incoming
  have clock : StateMsg.timeNat row.statePull = c.timeline.start i.val := incoming
  have locHist := replay
  obtain ⟨_,_,all⟩ := locHist
  cases effect : effectPush? loc row with
  | none =>
    have fixed {e : Pair} (m : e ∈ paths loc) (lo : c.timeline.start i.val < MemoryMsg.timeNat e.2)
        (hi : MemoryMsg.timeNat e.2 ≤ c.timeline.start (i.val+1)) : e.2.value = e.1.value := by
      by_contra change
      obtain ⟨key,emitted,time⟩ := changed_at replay h c i loc m change lo hi
      exact absent_effect effect emitted key (clock ▸ time)
    rcases (all loc).2.1 with ⟨_,_,empty⟩ | ⟨first,last,_,_,seed,walk,ordered⟩
    · simp only [MemoryPaths.wordAt,empty,List.map_nil,heldAt]
    · rw [MemoryPaths.wordAt,MemoryPaths.wordAt,seed,Option.map_some,Option.map_some]
      exact congrArg some (memory_window_stable walk ordered (c.timeline.start_le_of_le (Nat.le_succ _)) (fun _ m => fixed m))
  | some msg =>
    obtain ⟨emitted,key,time⟩ := WriteObservationHistory.effectPush?_some effect
    rw [clock] at time
    obtain ⟨prior,m⟩ := replay.cpu_push (c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)) emitted
    rw [key] at m
    rcases (all loc).2.1 with ⟨_,_,empty⟩ | ⟨first,last,_,_,seed,walk,ordered⟩
    · rw [empty] at m; cases m
    rw [MemoryPaths.wordAt,seed,Option.map_some]
    have bound := writeOffset_le loc
    have gap := c.timeline.gap i.val
    apply congrArg some
    have atPush := memory_window_push first.value.toBitVec64 (xs := paths loc) ordered (edge := (prior,msg)) m
    refine (memory_window_stable walk ordered (lo := MemoryMsg.timeNat msg) (hi := c.timeline.start (i.val+1)) (by omega) ?_).trans atPush
    intro e inside newer early
    by_contra change
    have later : c.timeline.start i.val < MemoryMsg.timeNat e.2 := by omega
    obtain ⟨_,_,same⟩ := changed_at replay h c i loc inside change later early
    omega

/-- At every cut of the full CPU walk (including the two endpoints), physical timestamp
replay computes exactly the word obtained by folding the actual CPU effect slots from the
realized source. Any number of intervening read-backs and refreshes are included. -/
theorem RealizedMemoryReplay.wordAt_cpu_prefix (replay : RealizedMemoryReplay w paths)
    (h : ReplayInputs w) (c : GroundingCarrier (cpuBoundary w)) {n : Nat} (inside : n ≤ c.ordered.length)
    (loc : MemLoc) (bound : loc.busAddress < 2^48) :
    paths.wordAt source loc (c.timeline.start n) =
      some (wordAt source.sail.memorySnapshot (c.ordered.map (eventFacts (cpuBoundary w).data (cpuWords w))) n loc).toBitVec64 := by
  induction n with
  | zero =>
    have sourceValid := (LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte).2.1
    simpa only [wordAt,List.take_zero,List.foldl_nil,Semantics.toBitVec64_bitVecToWord] using
      (initial_word replay h c loc).trans (sourceValid.memory.locContent_of_address_lt loc bound)
  | succ n ih =>
    have lt : n < c.ordered.length := by omega
    have step := slot_word replay h c ⟨n,lt⟩ loc
    simp only [wordAt, List.take_succ_eq_append_getElem (show n < (c.ordered.map (eventFacts (cpuBoundary w).data (cpuWords w))).length by simpa only [List.length_map]),
      List.foldl_append,List.foldl_cons,List.foldl_nil,List.getElem_map,carry]
    cases effect : effectPush? loc (eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[n])
    · simpa only [effect,Option.map_none,Option.getD_none,ih lt.le,wordAt] using step
    · simpa only [effect,Option.map_some,Option.getD_some] using step

end SP1Clean.Export.WriteObservationAssembly
