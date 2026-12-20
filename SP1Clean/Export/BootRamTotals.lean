module

public import SP1Clean.Export.BootRamLanes
public import SP1Clean.Export.BootRamSupport
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact debit and credit totals for RAM edits

Each lane contributes at most one byte per physical slot, so each column
has a natural lift bounded by the public edit capacity. Only after lifting
the columns do we add the eight counts and apply the sparse patch identity.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamTotals
open Semantics FinalMemoryChange TraceGen.MemoryHistoryAccess BootRamLanes BootRamSupport

private def charge (j : Fin 8) : MemLoc → BitVec 64 → Nat
  | .reg _, _ => 0
  | .ram _, v => if v.extractLsb' (8 * j.val) 8 ≠ 0 then 1 else 0

private theorem charge_le (j : Fin 8) (loc : MemLoc) (v : BitVec 64) : charge j loc v ≤ 1 := by
  cases loc with
  | reg _ => exact Nat.zero_le _
  | ram _ =>
    simp only [charge]
    split <;> decide

private theorem sum_charge (loc : MemLoc) (v : BitVec 64) (inside : loc.busAddress < 2^48) :
    (∑ j, charge j loc v) = payloadCost loc v := by
  cases loc with
  | reg _ => simp [charge, payloadCost]
  | ram cell =>
    rw [payloadCost_ram cell v inside]
    exact Finset.sum_boole (R := Nat) (fun j : Fin 8 => v.extractLsb' (8 * j.val) 8 ≠ 0) Finset.univ

private theorem weight_eq (loc : MemLoc) (v : BitVec 64) (j : Fin 8) :
    weight (encode (p := SP1Prime) loc).ram ((v.extractLsb' (8 * j.val) 8).toNat : SP1Field) =
      (charge j loc v : SP1Field) := by
  cases loc with
  | reg _ => simp [encode, weight_off, charge]
  | ram _ =>
    let b := v.extractLsb' (8 * j.val) 8
    change weight 1 (b.toNat : SP1Field) = ((if b ≠ 0 then 1 else 0 : Nat) : SP1Field)
    by_cases zero : b = 0
    · simp [weight, zero]
    · have nz : (b.toNat : SP1Field) ≠ 0 := by
        intro eq
        have val := congrArg ZMod.val eq
        rw [ZMod.val_natCast_of_lt (b.isLt.trans (by decide : 2^8 < SP1Prime)), ZMod.val_zero] at val
        exact zero (BitVec.eq_of_toNat_eq val)
      rw [weight, ite_eq_right nz, ite_eq_left zero, Nat.cast_one]

-- The same counting argument applies to the original source and to the replacement.
private def column (es : List (MemLoc × BitVec 64)) (read : MemLoc × BitVec 64 → BitVec 64) (j : Fin 8) : Nat :=
  (es.map fun e => charge j e.1 (read e)).sum

private theorem column_le (es : List (MemLoc × BitVec 64)) (read : MemLoc × BitVec 64 → BitVec 64) (j : Fin 8) :
    column es read j ≤ es.length := by
  unfold column
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_comm es.length]
    exact Nat.add_le_add (charge_le _ _ _) ih

private theorem sum_column (es : List (MemLoc × BitVec 64)) (read : MemLoc × BitVec 64 → BitVec 64)
    (inside : ∀ e ∈ es, e.1.busAddress < 2^48) :
    (∑ j, column es read j) = (es.map fun e => payloadCost e.1 (read e)).sum := by
  unfold column
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp inside
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, sum_charge _ _ here, ih rest]

private def expected (e : Option (MemLoc × BitVec 64)) (read : MemLoc × BitVec 64 → BitVec 64) (j : Fin 8) : SP1Field :=
  (e.map fun p => (charge j p.1 (read p) : SP1Field)).getD 0

private theorem expected_sum (es : List (Option (MemLoc × BitVec 64))) (read : MemLoc × BitVec 64 → BitVec 64) (j : Fin 8) :
    (es.map fun e => expected e read j).sum = (column (es.filterMap id) read j : SP1Field) := by
  induction es with
  | nil => simp [column]
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases e <;> simp [expected, column]

variable {n : Nat}

private theorem assemble (slots : Vector (Option (MemLoc × BitVec 64)) n) (read : MemLoc × BitVec 64 → BitVec 64) (j : Fin 8)
    (values : Fin n → SP1Field) (atSlot : ∀ i : Fin n, values i = expected slots[i.val] read j) :
    (List.ofFn values).sum = (column (slots.toList.filterMap id) read j : SP1Field) := by
  rw [← expected_sum]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi _
    have bound : i < n := by simpa using hi
    simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
    exact atSlot ⟨i, bound⟩

variable {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
variable {counts : BootChangeCheck.Counts s SP1Field} {w : ProvableVector BootRamBytes.Witness n SP1Field}
variable {z : Flags n SP1Field}

private theorem slot_weights (ok : BootChangeCheck.Valid s x counts)
    (bytes : (BootRamBytes.circuit n).Spec (x.1, w)) (checked : Valid lane.Spec (x.1, w) z)
    (i : Fin n) (j : Fin 8) (e : Option (MemLoc × BitVec 64)) (same : x.1.1[i.val] = encodeSlot e) :
    z[i.val].1[j.val] = expected e (fun u => s.read u.1) j ∧
      z[i.val].2[j.val] = expected e Prod.snd j := by
  have old : z[i.val].1[j.val] = weight x.1.1[i.val].1.2.ram w[i.val].before[j.val] :=
    (checked i j).1
  have new : z[i.val].2[j.val] = weight x.1.1[i.val].1.2.ram w[i.val].after[j.val] :=
    (checked i j).2
  rw [same] at old new
  cases e with
  | none => exact ⟨old.trans (weight_off _), new.trans (weight_off _)⟩
  | some e =>
    obtain ⟨src, dst⟩ := BootRamBytes.live_bytes ok bytes i e.1 e.2 same j
    rw [src] at old
    rw [dst] at new
    exact ⟨old.trans (weight_eq e.1 (s.read e.1) j), new.trans (weight_eq e.1 e.2 j)⟩

/-- Arbitrary accepted bytes and indicators determine bounded lane counts.
Their natural sums are the exact debits and credits of the decoded patch. -/
theorem exact_counts (ok : BootChangeCheck.Valid s x counts)
    (bytes : (BootRamBytes.circuit n).Spec (x.1, w)) (checked : Valid lane.Spec (x.1, w) z) :
    ∃ d c : Fin 8 → Nat, (∀ j, d j ≤ n ∧ c j ≤ n) ∧
      (∀ j, debit z j = (d j : SP1Field) ∧ credit z j = (c j : SP1Field)) ∧
      (∑ j, d j) = ((BootChangeCheck.entries x.1.1).map fun e => payloadCost e.1 (s.read e.1)).sum ∧
      (∑ j, c j) = ((BootChangeCheck.entries x.1.1).map fun e => payloadCost e.1 e.2).sum := by
  obtain ⟨slots, eq, minimal⟩ := BootChangeCheck.extract ok
  have same : BootChangeCheck.entries x.1.1 = slots.toList.filterMap id := by
    rw [eq, BootChangeCheck.entries_encode]
  simp only [MemorySnapshot.minimalPatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at minimal
  rw [same]
  let es := slots.toList.filterMap id
  let old (e : MemLoc × BitVec 64) := s.read e.1
  have inside : ∀ e ∈ es, e.1.busAddress < 2^48 := fun e h => (minimal.2 e h).1
  have room : es.length ≤ n := by
    simpa only [es, Vector.length_toList] using List.length_filterMap_le id slots.toList
  refine ⟨column es old, column es Prod.snd, ?_, ?_, sum_column es old inside, sum_column es Prod.snd inside⟩
  · exact fun j => ⟨(column_le es old j).trans room, (column_le es Prod.snd j).trans room⟩
  · intro j
    have read (i : Fin n) : x.1.1[i.val] = encodeSlot slots[i.val] := by rw [eq, Vector.getElem_map]
    have each := fun i => slot_weights ok bytes checked i j _ (read i)
    exact ⟨assemble slots old j (fun i => z[i.val].1[j.val]) (fun i => (each i).1),
      assemble slots Prod.snd j (fun i => z[i.val].2[j.val]) (fun i => (each i).2)⟩

/-- Each column fits separately even when all eight columns together could
wrap in the field. The occupancy equation holds over the naturals. -/
theorem balance (ok : BootChangeCheck.Valid s x counts)
    (bytes : (BootRamBytes.circuit n).Spec (x.1, w)) (checked : Valid lane.Spec (x.1, w) z) :
    ∃ d c : Fin 8 → Nat, (∀ j, d j ≤ n ∧ c j ≤ n) ∧
      (∀ j, debit z j = (d j : SP1Field) ∧ credit z j = (c j : SP1Field)) ∧
      support (s.applyPatch (BootChangeCheck.entries x.1.1)) + (∑ j, d j) = support s + (∑ j, c j) := by
  obtain ⟨d, c, bounded, values, old, new⟩ := exact_counts ok bytes checked
  refine ⟨d, c, bounded, values, ?_⟩
  rw [old, new]
  apply support_patch
  obtain ⟨slots, eq, minimal⟩ := BootChangeCheck.extract ok
  rw [eq, BootChangeCheck.entries_encode]
  simp only [MemorySnapshot.minimalPatch, Bool.and_eq_true, decide_eq_true_eq] at minimal
  exact minimal.1

end SP1Clean.Export.BootRamTotals
