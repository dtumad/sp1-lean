import SP1Clean.Proofs.Completeness.WordIntervalReads
import SP1Clean.Proofs.Completeness.MixedMemoryValues

/-! # Guest-buffer intervals that retain one source word at every execution cut

An original RAM touch divides the source memory into regions that require the chronological
Memory history and regions that can share a fixed snapshot opening. Selecting the regions uses
the actual compiled accesses, including refreshes and padded HINT_READ writes.
-/

namespace SP1Clean.TraceGen.QuietWordIntervals

open Semantics Machine FormalModel.Shard

/-- The aligned indices of original RAM accesses. Register keys occupy a separate address space. -/
def touchedCells (stream : List MemoryHistoryAccess) : Finset ℕ :=
  ((touchedMemoryLocations stream).filterMap fun
    | .ram c => some c.toNat
    | .reg _ => none).toFinset

private theorem mem_touchedCells (stream : List MemoryHistoryAccess) (cell : RamCell) :
    cell.toNat ∈ touchedCells stream ↔ MemLoc.ram cell ∈ touchedMemoryLocations stream := by
  simp only [touchedCells, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨key, member, eqn⟩
    cases key with
    | reg _ => cases eqn
    | ram other =>
      have same : other = cell := BitVec.eq_of_toNat_eq (Option.some.inj eqn)
      exact same ▸ member
  · exact fun member => ⟨.ram cell, member, rfl⟩

/-- A touched cell uses its chronological history. Each other cell keeps its original word. -/
def sourceValue (memory : ByteMemory) (touched : Finset ℕ) (i : ℕ) : Option (BitVec 64) :=
  if i ∈ touched then none else some (memory.readWord (i * 8))

/-- The exact changes can occur only at a source change or on either side of an original touch. -/
def partition (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) :
    MemoryInterval.ChangePoints (sourceValue memory touched) limit where
  points := ((memory.wordPartition limit).points ∪ touched ∪ touched.image Nat.succ).filter
    fun i => 0 < i ∧ i < limit ∧ sourceValue memory touched (i - 1) ≠ sourceValue memory touched i
  mem_iff i := by
    rw [Finset.mem_filter]
    refine ⟨And.right, fun change => ⟨?_, change⟩⟩
    by_cases present : i ∈ touched
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ present)
    by_cases previous : i - 1 ∈ touched
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i - 1, previous, by omega⟩)
    apply Finset.mem_union_left _ (Finset.mem_union_left _ _)
    apply ((memory.wordPartition limit).mem_iff i).mpr
    exact ⟨change.1,change.2.1,fun eqn => change.2.2 (by simp only [sourceValue, present, previous, ite_false, eqn])⟩

/-- No buffer length appears in the physical change-point bound. -/
theorem points_bound (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) :
    (partition memory limit touched).points.card ≤ (memory.wordPartition limit).points.card + 2 * touched.card := by
  let changes := (memory.wordPartition limit).points
  have a := Finset.card_union_le changes touched
  have b := Finset.card_union_le (changes ∪ touched) (touched.image Nat.succ)
  have c : (touched.image Nat.succ).card ≤ touched.card := Finset.card_image_le
  have d : (partition memory limit touched).points.card ≤ (changes ∪ touched ∪ touched.image Nat.succ).card := Finset.card_filter_le ..
  change _ ≤ changes.card + 2 * touched.card
  omega

/-- A quiet row lies in one original fixed word interval and contains no original RAM access. -/
theorem quiet_row (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ)
    {row : MemoryInterval (Option (BitVec 64))} (member : row ∈ (partition memory limit touched).rows)
    {value : BitVec 64} (quiet : row.value = some value) :
    (∀ i, row.Contains i → i ∉ touched) ∧
    ∃ original ∈ (memory.wordPartition limit).rows, original.lower ≤ row.lower ∧
      row.upper ≤ original.upper ∧ original.value = value := by
  have facts (i : ℕ) (inside : row.Contains i) : i ∉ touched ∧ memory.readWord (i * 8) = value := by
    have same := ((partition memory limit touched).sound member i inside).2.trans quiet
    by_cases used : i ∈ touched
    · simp [sourceValue,used] at same
    · exact ⟨used,by simpa only [sourceValue,used,ite_false,Option.some.injEq] using same⟩
  have bounds := (partition memory limit touched).bounds member
  exact ⟨fun i hi => (facts i hi).1,
    ((memory.wordPartition limit).covers_span_iff bounds.1 bounds.2.1 value).mpr (fun i lo hi => (facts i ⟨lo,hi⟩).2)⟩

/-- Each covered cell takes exactly the branch prescribed by the original Memory key set. -/
theorem cover (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (span : MemorySpan)
    (within : span.pastLastCell ≤ limit) {cell : ℕ} (requested : cell ∈ span.cells) :
    ∃ row ∈ (partition memory limit touched).intersecting (span.address / 8) span.pastLastCell,
      row.Contains cell ∧ ((row.value = none ↔ cell ∈ touched) ∧
        ∀ value, row.value = some value → cell ∉ touched ∧ memory.readWord (cell * 8) = value) := by
  let part := partition memory limit touched
  obtain ⟨lo,hi⟩ := (span.mem_cells_iff_range cell).mp requested
  obtain ⟨row,mem,inside⟩ := part.covers (hi.trans_le within)
  have same := (part.sound mem cell inside).2.symm
  refine ⟨row,(part.mem_intersecting ..).mpr ⟨mem,by obtain ⟨_,_⟩ := inside; omega⟩,inside,?_⟩
  rw [same]
  by_cases used : cell ∈ touched <;> simp [sourceValue,used]

/-- All aligned words of a nonempty quiet block incur exactly one source membership request. -/
theorem single_opening (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ)
    {row : MemoryInterval (Option (BitVec 64))} (member : row ∈ (partition memory limit touched).rows)
    {value : BitVec 64} (quiet : row.value = some value) :
    ((memory.wordPartition limit).intersecting row.lower row.upper).length = 1 := by
  obtain ⟨_,original,existsRow,lo,hi,same⟩ := quiet_row memory limit touched member quiet
  have bounds := (partition memory limit touched).bounds member
  rw [(memory.wordPartition limit).intersecting_length bounds.1 bounds.2.1]
  have empty : ((memory.wordPartition limit).points.filter (fun i => row.lower < i ∧ i < row.upper)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i present
    obtain ⟨change,after,before⟩ := Finset.mem_filter.mp present
    have different := (((memory.wordPartition limit).mem_iff i).mp change).2.2
    exact different (((memory.wordPartition limit).sound existsRow (i-1) ⟨by omega,by omega⟩).2.trans
      ((memory.wordPartition limit).sound existsRow i ⟨by omega,by omega⟩).2.symm)
  simp [empty]

/-- At every CPU cut the actual Sail value throughout any selected quiet row equals its word. -/
theorem sail_at_cut {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {cut : ℕ} {current : ExecutionState} {frontier : AccessFrontier}
    (atCut : mixedAccessPrefix (policy SP1Prime image) image.program source.realize events cut = some (current,frontier))
    {row : MemoryInterval (Option (BitVec 64))}
    (member : row ∈ (partition source.sail.memory (2^45) (touchedCells (MixedMemoryHistory.stream image source events rows))).rows)
    {value : BitVec 64} (quiet : row.value = some value)
    (cell : RamCell) (valid : (MemLoc.ram cell).CanonicalAddress) (inside : row.Contains cell.toNat) :
    locContent current.sail (.ram cell) = some value := by
  let stream := MixedMemoryHistory.stream image source events rows
  let part := partition source.sail.memory (2^45) (touchedCells stream)
  have absent := (quiet_row source.sail.memory _ _ member quiet).1 cell.toNat inside
  have untouched := mt (mem_touchedCells stream cell).mpr absent
  have empty : memoryHistoryAt stream (.ram cell) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a used
    obtain ⟨present, same⟩ := List.mem_filter.mp used
    exact untouched (mem_touchedMemoryLocations.mpr ⟨a,present,of_decide_eq_true same⟩)
  have original := (part.sound member cell.toNat inside).2.trans quiet
  rw [sourceValue,ite_eq_right absent] at original
  have held := MixedMemoryHistory.heldAt_cut run routed atCut (.ram cell) valid
  change locContent current.sail (.ram cell) = some (MemoryHistoryAccess.heldAt _ _ (memoryHistoryAt stream (.ram cell))) at held
  rw [empty] at held
  exact held.trans original

end SP1Clean.TraceGen.QuietWordIntervals
