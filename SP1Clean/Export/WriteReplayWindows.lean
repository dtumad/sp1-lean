module

public import SP1Clean.Export.WriteRealizedReplay

/-! # How a physical Memory path changes between two actual observation cuts -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Semantics Soundness Channels
open TraceGen.MemoryHistoryAccess (heldAt ofRecords)

private theorem held_before (xs : List (MemoryRecordChain.Pair SP1Prime)) (seed : BitVec 64) (t : Nat)
    (early : ∀ e ∈ xs, t < MemoryMsg.timeNat e.2) : heldAt seed t (xs.map ofRecords) = seed := by
  cases xs with
  | nil => rfl
  | cons e xs => exact ite_eq_left (early e List.mem_cons_self)

private theorem later_of_head {e : MemoryRecordChain.Pair SP1Prime} {xs : List (MemoryRecordChain.Pair SP1Prime)} (ordered : ((e :: xs).map fun q => MemoryMsg.timeNat q.2).Pairwise (· < ·)) :
    ∀ f ∈ xs, MemoryMsg.timeNat e.2 < MemoryMsg.timeNat f.2 := by
  intro f m
  exact (List.pairwise_cons.mp ordered).1 _ (List.mem_map_of_mem m)

/-- A linked chronological Memory path cannot change the held word between two clocks if
every physical edge in that half-open interval preserves its value. The inclusive upper
bound permits read-backs at the exact incoming clock of the next CPU row. -/
theorem memory_window_stable {xs : List (MemoryRecordChain.Pair SP1Prime)} {first last : MemoryMsg SP1Field}
    (walk : Multiset.Walk.IsWalk id first last xs) (ordered : (xs.map fun q => MemoryMsg.timeNat q.2).Pairwise (· < ·))
    {lo hi : Nat} (within : lo ≤ hi)
    (preserved : ∀ e ∈ xs, lo < MemoryMsg.timeNat e.2 → MemoryMsg.timeNat e.2 ≤ hi → e.2.value = e.1.value) :
    heldAt first.value.toBitVec64 hi (xs.map ofRecords) = heldAt first.value.toBitVec64 lo (xs.map ofRecords) := by
  induction xs generalizing first with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨rfl,tail⟩ := walk
    have increasing := later_of_head ordered
    have rest := ih tail (List.pairwise_cons.mp ordered).2 (fun q mq => preserved q (List.mem_cons_of_mem _ mq))
    change (if hi < MemoryMsg.timeNat e.2 then e.1.value.toBitVec64 else _) =
      (if lo < MemoryMsg.timeNat e.2 then e.1.value.toBitVec64 else _)
    simp only [ofRecords, id_eq] at rest ⊢
    by_cases future : hi < MemoryMsg.timeNat e.2
    · rw [ite_eq_left future,ite_eq_left (within.trans_lt future)]
    rw [ite_eq_right future]
    by_cases opened : lo < MemoryMsg.timeNat e.2
    · rw [ite_eq_left opened,rest,held_before _ _ _ (fun q mq => opened.trans (increasing q mq)),
        preserved e List.mem_cons_self opened (Nat.le_of_not_gt future)]
    · rw [ite_eq_right opened,rest]

/-- At an actual edge's push clock the selected word is its physical pushed word. -/
theorem memory_window_push {xs : List (MemoryRecordChain.Pair SP1Prime)} (seed : BitVec 64)
    (ordered : (xs.map fun q => MemoryMsg.timeNat q.2).Pairwise (· < ·))
    {edge : MemoryRecordChain.Pair SP1Prime} (inside : edge ∈ xs) :
    heldAt seed (MemoryMsg.timeNat edge.2) (xs.map ofRecords) = edge.2.value.toBitVec64 := by
  induction xs generalizing seed with
  | nil => cases inside
  | cons e xs ih =>
    have tail := later_of_head ordered
    change (if MemoryMsg.timeNat edge.2 < MemoryMsg.timeNat e.2 then seed else _) = _
    rcases List.mem_cons.mp inside with rfl | remains
    · rw [ite_eq_right (Nat.lt_irrefl _)]
      exact held_before _ _ _ tail
    · rw [ite_eq_right (Nat.not_lt_of_ge (tail edge remains).le)]
      exact ih _ (List.pairwise_cons.mp ordered).2 remains

end SP1Clean.Export.WriteObservationAssembly
