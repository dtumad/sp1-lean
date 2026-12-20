module

public import SP1Clean.Proofs.Completeness.WriteSparseOrder
public import SP1Clean.Proofs.Completeness.QuietWordIntervals

/-! # Looking up the original Memory edge for an untouched span

The physical walk visits the ordered register and RAM providers and then its terminal
row. A binary search on that same key array finds consecutive ranks on either side of
a quiet span. Both sentinels participate, including when the original inventory is empty.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.SparseBoundary

open Circuit Semantics TraceGen

/-- The rank pair at a physical boundary position. The last position is the terminal row. -/
@[expose] def gapAt (keys : Array ℕ) (pos : Fin (keys.size + 1)) : ℕ × ℕ :=
  (if prev : 0 < pos.val then keys[pos.val - 1]'(by have := pos.isLt; omega) + 1 else 0,
   if next : pos.val < keys.size then keys[pos.val] + 1 else 2^48 + 1)

/-- The position returned by a lower-bound search has a predecessor below the first
requested key and a successor at or above it, whenever those entries exist. -/
structure GapPosition (keys : Array ℕ) (first : ℕ) where
  /-- The outgoing rank belongs to this provider or the terminal at the array length. -/
  position : Fin (keys.size + 1)
  before : ∀ h : 0 < position.val, keys[position.val - 1]'(by have := position.isLt; omega) < first
  after : ∀ h : position.val < keys.size, first ≤ keys[position.val]

private def locate (keys : Array ℕ) (key lo hi : ℕ) (le : lo ≤ hi) (inside : hi ≤ keys.size)
    (before : ∀ h : 0 < lo, keys[lo-1]'(by omega) < key)
    (after : ∀ h : hi < keys.size, key ≤ keys[hi]) : GapPosition keys key :=
  if more : lo < hi then
    let m := (lo + hi) / 2
    have between : lo ≤ m ∧ m < hi := by dsimp only [m]; omega
    if left : keys[m]'(by omega) < key then
      locate keys key (m+1) hi (by omega) inside (fun _ => left) after
    else
      locate keys key lo m between.1 (by omega) before (fun _ => Nat.le_of_not_gt left)
  else
    by
      obtain rfl : lo = hi := Nat.le_antisymm le (Nat.le_of_not_gt more)
      exact ⟨⟨lo,by omega⟩,before,after⟩
termination_by hi-lo
decreasing_by all_goals omega

/-- Search in logarithmically many array probes. The returned position indexes the very
same predecessor/current pair carried by the sorted physical Memory rows. -/
def gapPosition (keys : Array ℕ) (first : ℕ) : GapPosition keys first :=
  locate keys first 0 keys.size (Nat.zero_le _) le_rfl (by omega) (by omega)

/-- A nonempty interval with no original address is strictly inside one original rank edge. -/
theorem gapPosition_covers (keys : Array ℕ) {first last : ℕ} (window : last < 2^48)
    (quiet : ∀ key ∈ keys, first ≤ key → last < key) :
    let edge := gapAt keys (gapPosition keys first).position
    edge.1 ≤ first ∧ last + 1 < edge.2 := by
  let cut := gapPosition keys first
  change (gapAt keys cut.position).1 ≤ _ ∧ _ < (gapAt keys cut.position).2
  constructor
  · simp only [gapAt]
    split
    next valid => exact cut.before valid
    next => omega
  · simp only [gapAt]
    split
    next valid => exact Nat.succ_lt_succ (quiet _ (Array.getElem_mem ..) (cut.after valid))
    next => omega

/-- The edge belongs to an active row of the original physical register or RAM provider,
or to its single fixed terminal. -/
@[expose] def HasEdge {F : Type} (start : ℕ) (rows : List (Terminal F)) (edge : ℕ × ℕ) : Prop :=
  (∃ ram, edge ∈ orderedInputs ram (fun previous r => (previous,r.key + 1)) start rows) ∨
    edge = (lastCursor start rows,2^48 + 1)

/-- All consecutive rank pairs in their original cursor order, followed by the terminal. -/
@[expose] def rowEdges {F : Type} (previous : ℕ) : List (Terminal F) → List (ℕ × ℕ)
  | [] => [(previous,2^48 + 1)]
  | row :: rows => (previous,row.key + 1) :: rowEdges (row.key + 1) rows

private theorem rowEdges_physical {F : Type} (rows : List (Terminal F)) (start : ℕ) {edge : ℕ × ℕ}
    (inside : edge ∈ rowEdges start rows) : HasEdge start rows edge := by
  induction rows generalizing start with
  | nil => exact Or.inr (List.mem_singleton.mp inside)
  | cons r rs ih =>
    rcases List.mem_cons.mp inside with rfl | next
    · exact Or.inl ⟨r.ram, by simp [orderedInputs]⟩
    · rcases ih _ next with ⟨ram,mem⟩ | terminal
      · refine Or.inl ⟨ram,?_⟩
        simp only [orderedInputs]
        split
        · exact List.mem_cons_of_mem _ mem
        · exact mem
      · exact Or.inr terminal

private theorem rowEdges_get {F : Type} (rows : List (Terminal F)) (previous i : ℕ) (hi : i ≤ rows.length) :
    (if h : 0 < i then (rows[i-1]'(by omega)).key + 1 else previous,
      if h : i < rows.length then rows[i].key + 1 else 2^48 + 1) ∈ rowEdges previous rows := by
  induction rows generalizing previous i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [rowEdges]
  | cons r rs ih =>
    cases i with
    | zero => simp [rowEdges]
    | succ i =>
      apply List.mem_cons_of_mem
      have tail := ih (r.key+1) i (by simpa using hi)
      cases i <;> simpa [Nat.succ_lt_succ_iff] using tail

/-- Every array position denotes an actual physical edge, including the terminal index. -/
theorem gapAt_physical {F : Type} (rows : List (Terminal F)) (i : Fin ((rows.map Terminal.key).toArray.size + 1)) :
    HasEdge 0 rows (gapAt (rows.map Terminal.key).toArray i) := by
  apply rowEdges_physical
  have bound : i.val ≤ rows.length := by have := i.isLt; simpa only [List.size_toArray,List.length_map,Nat.lt_succ_iff] using this
  simpa only [gapAt,List.size_toArray,List.length_map,List.getElem_toArray,List.getElem_map] using rowEdges_get rows 0 i.val bound

/-- Full-width encodings include the terminal rank, one past the 48-bit address window. -/
theorem gapAt_bounds (keys : Array ℕ) (bounded : ∀ k ∈ keys, k < 2^48) (i : Fin (keys.size + 1)) :
    (gapAt keys i).1 < 2^64 ∧ (gapAt keys i).2 < 2^64 := by
  constructor <;> simp only [gapAt] <;> split
  · have := bounded (keys[i.val - 1]'(by have := i.isLt; omega)) (Array.getElem_mem ..)
    omega
  · decide
  · have := bounded keys[i.val] (Array.getElem_mem ..)
    omega
  · decide

/-- An untouched x12 still needs its temporal register record when the shard performs WRITE.
Untouched guest words use the clipped source intervals. -/
@[expose] def registerRequests (needsLength : Bool) : List ℕ := if needsLength then [12] else []

/-- Every address in the clipped guest interval is absent from the original physical key array.
This uses the same authenticated history, including HINT writes, that supplies the ordered rows. -/
theorem opening_excludes_keys {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]
    (snapshot : MemorySnapshot) (stream : List MemoryHistoryAccess) (layout : MemoryAddressesInLayout stream)
    (needsLength : Bool) (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (buffer : MemorySpan) (guest : 2^16 ≤ buffer.address / 8 * 8) {s : MemorySpan}
    (used : s ∈ QuietWordIntervals.openings snapshot.memory (2^45) (QuietWordIntervals.touchedCells stream) buffer) :
    ∀ key ∈ ((terminals snapshot stream (registerRequests needsLength) data hint).map Terminal.key).toArray,
      s.address ≤ key → (s.pastLastCell - 1) * 8 < key := by
  obtain ⟨aligned,lower,_,_,_,untouched,_⟩ := QuietWordIntervals.opening_geometry _ _ _ _ used
  intro key present after
  rw [List.mem_toArray,terminals_keys _ _ _ layout.canonical,mem_keys,memoryInitialEntries_addresses] at present
  rcases present with original | ⟨extra,_⟩
  · obtain ⟨loc,mem,rfl⟩ := List.mem_map.mp original
    cases loc with
    | reg index =>
      change s.address ≤ index.toNat at after
      have bound := index.isLt
      omega
    | ram cell =>
      change s.address ≤ cell.toNat * 8 at after
      change _ < cell.toNat * 8
      have touched := (QuietWordIntervals.mem_touchedCells stream cell).mpr mem
      by_contra! before
      exact untouched cell.toNat (by omega) (by omega) touched
  · have eq : key = 12 := by
      cases needsLength <;> simp [registerRequests] at extra
      exact extra
    omega

end SP1Clean.WriteProbe.SparseBoundary
