module

public import SP1Clean.Proofs.Completeness.MemoryPayload
import SP1Clean.Semantics.Execution.ExecutionMemory
public import SP1Clean.Semantics.Memory.MemoryPatch
import SP1Clean.Semantics.Transition.SnapshotView

/-! # Exact RAM occupancy after a sparse opening

The boundary resource counts live bytes in the represented RAM window.
A distinct opening permits one debit and one credit per edited word, both
computed from the original snapshot and the supplied replacement. Registers
including x0 contribute zero even when the patch changes their values.
-/

public section

namespace SP1Clean.Export.BootRamSupport
open Semantics TraceGen.MemoryHistoryAccess

/-- The RAM summand of `ExecutionSnapshot.resources .boundaryBytes`. -/
@[expose] def support (s : MemorySnapshot) : Nat :=
  (s.memory.supportBelow NativeLayout.sailMemory.upper).card

/-- The transfer-history measure also counts arbitrary sparse snapshots.
Only RAM is read, so the auxiliary execution frame needs no register contents. -/
theorem support_eq_wordPayload (s : MemorySnapshot) :
    support s = wordPayload (fun loc => some (s.read loc)) := by
  let frame : ExecutionSnapshot := ⟨{ registers := ∅, memory := s.memory }, {}, 0⟩
  have measured := memorySupport_eq_word_sum frame.realize frame.memory_present
  rw [frame.memorySupport_eq] at measured
  rw [wordPayload_eq_sum]
  refine measured.trans ?_
  apply Finset.sum_congr rfl
  intro i member
  let cell : RamCell := BitVec.ofNat 61 i
  have bound : i < 2^45 := Finset.mem_range.mp member
  have inside : cell.toNat * 8 < 2^48 := by
    have index : cell.toNat = i := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
    omega
  have read : frame.sail.locationValues (.ram cell) = some (s.read (.ram cell)) := by
    change (if cell.toNat * 8 < 2^48 then some (s.read (.ram cell)) else none) = _
    exact ite_eq_left inside
  change liveOctets ((locContent frame.sail.realize (.ram cell)).getD 0) =
    liveOctets (s.read (.ram cell))
  rw [← frame.sail.locationValues_eq, read, Option.getD_some]

/-- In-window RAM is charged once for each nonzero little-endian lane. -/
theorem payloadCost_ram (cell : RamCell) (v : BitVec 64)
    (inside : (MemLoc.ram cell).busAddress < 2^48) :
    payloadCost (.ram cell) v =
      (Finset.univ.filter fun i : Fin 8 => v.extractLsb' (8 * i.val) 8 ≠ 0).card := by
  change cell.toNat * 8 < 2^48 at inside
  change (if cell.toNat < 2^45 then liveOctets v else 0) = _
  rw [ite_eq_left (show cell.toNat < 2^45 by omega), liveOctets]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  fin_cases i <;> rfl

/-- A write replaces exactly one location, including for out-of-window words. -/
theorem support_setWord (s : MemorySnapshot) (loc : MemLoc) (v : BitVec 64) :
    support (s.setWord loc v) + payloadCost loc (s.read loc) = support s + payloadCost loc v := by
  have put : (fun k => some ((s.setWord loc v).read k)) =
      Function.update (fun k => some (s.read k)) loc (some v) := by
    funext k
    rw [MemorySnapshot.read_setWord]
    by_cases eq : loc = k
    · subst k
      simp
    · rw [ite_eq_right eq, Function.update_of_ne (Ne.symm eq)]
  rw [support_eq_wordPayload, support_eq_wordPayload, put]
  exact wordPayload_update (fun k => some (s.read k)) loc (s.read loc) v rfl

/-- Distinct keys allow all debits to use the original source lookup.
Changes of zero cost and value-preserving writes are allowed. -/
theorem support_patch (s : MemorySnapshot) (es : List (MemLoc × BitVec 64))
    (distinct : (es.map Prod.fst).Nodup) :
    support (s.applyPatch es) + (es.map fun e => payloadCost e.1 (s.read e.1)).sum =
      support s + (es.map fun e => payloadCost e.1 e.2).sum := by
  induction es with
  | nil => simp [MemorySnapshot.applyPatch]
  | cons e es ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have untouched : (s.applyPatch es).read e.1 = s.read e.1 := by
      have absent : es.filter (fun x => decide (x.1 = e.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx eq
        exact fresh (List.mem_map.mpr ⟨x, hx, of_decide_eq_true eq⟩)
      simp [MemorySnapshot.read_applyPatch, absent]
    have step := support_setWord (s.applyPatch es) e.1 e.2
    rw [untouched] at step
    specialize ih tail
    simp only [List.map_cons, List.sum_cons]
    change support ((s.applyPatch es).setWord e.1 e.2) + _ = _
    omega

end SP1Clean.Export.BootRamSupport
