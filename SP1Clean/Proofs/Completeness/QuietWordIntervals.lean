module

public import SP1Clean.Proofs.Completeness.QuietWordPartition
public import SP1Clean.Proofs.Completeness.WordIntervalReads
public import SP1Clean.Proofs.Completeness.MixedMemoryValues

/-! # Guest-buffer intervals that retain one source word at every execution cut

An original RAM touch divides the source memory into regions that require the chronological
Memory history and regions that can share a fixed snapshot opening. Selecting the regions uses
the actual compiled accesses, including refreshes and padded HINT_READ writes.
-/

public section

open Clean

namespace SP1Clean.TraceGen.QuietWordIntervals

open Circuit Air.Flat Semantics Machine FormalModel.Shard

/-- The aligned indices of original RAM accesses. Register keys occupy a separate address space. -/
@[expose] def touchedCells (stream : List MemoryHistoryAccess) : Finset ℕ :=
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

/-- At an address absent from the complete physical Memory stream, every reachable Sail
state reads the same four-limb word as the incoming sparse snapshot. -/
theorem untouched_at_cut {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {cut : ℕ} {current : ExecutionState} {frontier : AccessFrontier}
    (atCut : mixedAccessPrefix (policy SP1Prime image) image.program source.realize events cut = some (current,frontier))
    (cell : RamCell) (valid : (MemLoc.ram cell).CanonicalAddress)
    (absent : cell.toNat ∉ touchedCells (MixedMemoryHistory.stream image source events rows)) :
    locContent current.sail (.ram cell) = some (source.sail.memory.readWord (cell.toNat * 8)) := by
  let stream := MixedMemoryHistory.stream image source events rows
  have untouched := mt (mem_touchedCells stream cell).mpr absent
  have empty : memoryHistoryAt stream (.ram cell) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a used
    obtain ⟨present, same⟩ := List.mem_filter.mp used
    exact untouched (mem_touchedMemoryLocations.mpr ⟨a,present,of_decide_eq_true same⟩)
  have held := MixedMemoryHistory.heldAt_cut run routed atCut (.ram cell) valid
  change locContent current.sail (.ram cell) = some (MemoryHistoryAccess.heldAt _ _ (memoryHistoryAt stream (.ram cell))) at held
  rw [empty] at held
  exact held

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
  have original := (part.sound member cell.toNat inside).2.trans quiet
  rw [sourceValue,ite_eq_right absent] at original
  exact (untouched_at_cut run routed atCut cell valid absent).trans original

end SP1Clean.TraceGen.QuietWordIntervals
