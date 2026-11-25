import SP1Clean.Proofs.Completeness.WordIntervalReads
import SP1Clean.Proofs.Completeness.MixedMemoryValues

/-! # Guest-buffer intervals that retain one source word at every execution cut

An original RAM touch divides the source memory into regions that require the chronological
Memory history and regions that can share a fixed snapshot opening. Selecting the regions uses
the actual compiled accesses, including refreshes and padded HINT_READ writes.
-/

namespace SP1Clean.TraceGen.QuietWordIntervals

open Circuit Air.Flat Semantics Machine FormalModel.Shard

/-- The aligned indices of original RAM accesses. Register keys occupy a separate address space. -/
def touchedCells (stream : List MemoryHistoryAccess) : Finset ℕ :=
  ((touchedMemoryLocations stream).filterMap fun
    | .ram c => some c.toNat
    | .reg _ => none).toFinset

theorem mem_touchedCells (stream : List MemoryHistoryAccess) (cell : RamCell) :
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

/-- The aligned byte footprint of the intersection with a caller's buffer. -/
private def clip (span : MemorySpan) (row : MemoryInterval (Option (BitVec 64))) : MemorySpan :=
  let first := max (span.address / 8) row.lower
  let stop := min span.pastLastCell row.upper
  ⟨first * 8, (stop - first) * 8⟩

/-- Clip a prepared partition to one buffer. The caller can reuse the same rows across WRITEs. -/
def openingsFromRows (rows : List (MemoryInterval (Option (BitVec 64)))) (span : MemorySpan) : List MemorySpan :=
  ((MemoryInterval.intersectingRows rows (span.address / 8) span.pastLastCell).filter fun r => r.value.isSome).map (clip span)

/-- Emit one original source opening for each quiet region of the buffer, in physical order. -/
def openings (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (span : MemorySpan) : List MemorySpan :=
  openingsFromRows (partition memory limit touched).rows span

/-- Every nonempty opening pays for at least one real aligned cell in the buffer. -/
theorem openings_length_le (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (span : MemorySpan)
    (bounded : span.pastLastCell ≤ limit) :
    (openings memory limit touched span).length ≤ span.pastLastCell - span.address / 8 := by
  let part := partition memory limit touched
  have le : (openings memory limit touched span).length ≤
      (part.intersecting (span.address / 8) span.pastLastCell).length :=
    (List.length_map ..).le.trans (List.length_filter_le ..)
  by_cases nonempty : span.address / 8 < span.pastLastCell
  · rw [part.intersecting_length nonempty bounded] at le
    have subset : part.points.filter (fun i => span.address / 8 < i ∧ i < span.pastLastCell) ⊆
        Finset.Ioo (span.address / 8) span.pastLastCell :=
      fun _ mem => Finset.mem_Ioo.mpr (Finset.mem_filter.mp mem).2
    have cards := Finset.card_le_card subset
    rw [Nat.card_Ioo] at cards
    omega
  · rw [part.intersecting_empty (Nat.le_of_not_gt nonempty), List.length_nil] at le
    omega

/-- Geometry and fixed-source provenance of one clipped, aligned quiet buffer segment. -/
structure OpeningGeometry (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (buffer s : MemorySpan) : Prop where
  aligned : s.address % 8 = 0
  bufferLower : buffer.address / 8 ≤ s.address / 8
  nonempty : s.address / 8 < s.pastLastCell
  bufferUpper : s.pastLastCell ≤ buffer.pastLastCell
  bounded : s.pastLastCell ≤ limit
  untouched : ∀ i, s.address / 8 ≤ i → i < s.pastLastCell → i ∉ touched
  fixed : ∃ original ∈ (memory.wordPartition limit).rows, original.lower ≤ s.address / 8 ∧ s.pastLastCell ≤ original.upper

/-- All cells of a compiler opening are untouched and belong to one original fixed word row. -/
theorem opening_geometry (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (span : MemorySpan)
    {s : MemorySpan} (used : s ∈ openings memory limit touched span) :
    OpeningGeometry memory limit touched span s := by
  obtain ⟨row,selected,rfl⟩ := List.mem_map.mp used
  obtain ⟨intersection,enabled⟩ := List.mem_filter.mp selected
  obtain ⟨member,nonempty⟩ := ((partition memory limit touched).mem_intersecting ..).mp intersection
  obtain ⟨value,quiet⟩ := Option.isSome_iff_exists.mp enabled
  obtain ⟨untouched,original,source,lo,hi,_⟩ := quiet_row _ _ _ member quiet
  let first := max (span.address / 8) row.lower
  let stop := min span.pastLastCell row.upper
  have ordered : first < stop := nonempty
  have left : row.lower ≤ first := le_max_right ..
  have right : stop ≤ row.upper := min_le_right ..
  have bottom : (clip span row).address / 8 = first := by simp [clip,first]
  have top : (clip span row).pastLastCell = stop := by
    change (if (stop-first)*8 = 0 then _ else (first*8+(stop-first)*8-1)/8+1) = stop
    split <;> omega
  constructor
  · simp [clip]
  · rw [bottom]; exact le_max_left ..
  · rwa [bottom,top]
  · rw [top]; exact min_le_left ..
  · rw [top]; exact right.trans ((partition memory limit touched).bounds member).2.1
  · rw [bottom,top]; exact fun i a b => untouched i ⟨left.trans a,b.trans_le right⟩
  · rw [bottom,top]; exact ⟨original,source,lo.trans left,right.trans hi⟩

/-- A lookup request from a clipped quiet region always selects exactly one fixed source row. -/
theorem opening_length (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (span : MemorySpan)
    {s : MemorySpan} (used : s ∈ openings memory limit touched span) :
    (WordIntervalReads.sourceRows memory limit s).length = 1 := by
  obtain ⟨_,_,nonempty,_,bounded,_,original,source,lo,hi⟩ := opening_geometry memory limit touched span used
  unfold WordIntervalReads.sourceRows
  rw [(memory.wordPartition limit).intersecting_length nonempty bounded]
  have empty : ((memory.wordPartition limit).points.filter (fun i => s.address/8 < i ∧ i < s.pastLastCell)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i present
    obtain ⟨change,after,before⟩ := Finset.mem_filter.mp present
    have different := (((memory.wordPartition limit).mem_iff i).mp change).2.2
    exact different (((memory.wordPartition limit).sound source (i-1) ⟨by omega,by omega⟩).2.trans
      ((memory.wordPartition limit).sound source i ⟨by omega,by omega⟩).2.symm)
  simp [empty]

/-- The unique row returned by the fixed lookup contains the entire clipped range,
including an opening whose exclusive endpoint is the end of the native address window. -/
theorem opening_source (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ) (buffer : MemorySpan)
    {s : MemorySpan} (used : s ∈ openings memory limit touched buffer) :
    ∃ original ∈ (memory.wordPartition limit).rows, WordIntervalReads.sourceRows memory limit s = [original] ∧
      original.lower ≤ s.address / 8 ∧ s.pastLastCell ≤ original.upper := by
  obtain ⟨_,_,nonempty,_,_,_,original,member,lo,hi⟩ := opening_geometry memory limit touched buffer used
  have occurs : original ∈ WordIntervalReads.sourceRows memory limit s :=
    ((memory.wordPartition limit).mem_intersecting ..).mpr ⟨member,by omega⟩
  obtain ⟨selected,single⟩ := List.length_eq_one_iff.mp (opening_length memory limit touched buffer used)
  rw [single] at occurs
  obtain rfl := List.mem_singleton.mp occurs
  exact ⟨_,member,single,lo,hi⟩

/-- Counting the genuine fixed requests across all buffers preserves duplicate quiet openings. -/
theorem requests_length {p : ℕ} [Fact p.Prime] (memory : ByteMemory) (limit : ℕ) (touched : Finset ℕ)
    (name : String) (buffers : List MemorySpan) :
    (WordIntervalReads.requests (p := p) memory limit name (buffers.flatMap (openings memory limit touched))).length =
      (buffers.flatMap (openings memory limit touched)).length := by
  let spans := buffers.flatMap (openings memory limit touched)
  have one (s : MemorySpan) (mem : s ∈ spans) : (WordIntervalReads.sourceRows memory limit s).length = 1 := by
    obtain ⟨buffer,_,inside⟩ := List.mem_flatMap.mp mem
    exact opening_length memory limit touched buffer inside
  change (WordIntervalReads.requests (p := p) memory limit name spans).length = spans.length
  rw [WordIntervalReads.requests,List.length_map,List.length_flatMap]
  change (spans.map (fun s => (WordIntervalReads.sourceRows memory limit s).length)).sum = spans.length
  rw [List.map_congr_left (g := fun _ => (1 : ℕ)) one, List.map_const', List.sum_replicate_nat]
  omega

/-- Build the padded source table for these openings with exact signed balance and size. -/
theorem funded_openings {p : ℕ} [Fact p.Prime] (memory : ByteMemory) (stream : List MemoryHistoryAccess)
    (name : String) (buffers : List MemorySpan) (data : ProverData (ZMod p)) :
    let spans := buffers.flatMap (openings memory (2^45) (touchedCells stream))
    let t := memory.wordTable (p := p) (2^45) name
    let reads := WordIntervalReads.requests memory (2^45) name spans
    ∃ ids, t.readers? reads = some ids ∧
      let table := t.buildMembership (WordIntervalReads.index_bound memory name)
        (fun i => ((ReaderCounts.counts ids)[i] : ZMod p)) data
      table.Constraints ∧ table.Guarantees ∧ table.length = t.height ∧
        (table.interactionsWith t.channel.toRaw ++ reads).length = t.height + spans.length ∧
        LogUpBalanced (table.interactionsWith t.channel.toRaw ++ reads) := by
  intro spans t reads
  obtain ⟨ids,selected,good,valid,height,paid⟩ := WordIntervalReads.funded memory name spans data
  refine ⟨ids,selected,good,valid,height,?_,paid⟩
  rw [List.length_append,t.buildMembership_interactions,List.length_ofFn]
  exact congrArg (t.height + ·) (requests_length (p := p) memory (2^45) (touchedCells stream) name buffers)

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
