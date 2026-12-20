module

public import SP1Clean.Semantics.Memory.WordIntervalTable
public import SP1Clean.Semantics.Memory.MemorySpan
public import ToClean.Air.StaticMembershipReaders

/-! # Counting fixed snapshot rows for guest buffer spans

The compiler intersects the aligned buffer with the stored word runs. Each intersection
requests its authentic fixed row once. Repeated spans pay again, including a repeated use
of the same fixed message. The cost follows the number of interior changes and nonempty spans.
-/

public section

open Clean

namespace SP1Clean.TraceGen.WordIntervalReads

open Circuit Air.Flat Semantics
variable {p : ℕ} [Fact p.Prime]

/-- The original fixed entries intersected by one read, without expanding its cell list. -/
@[expose] def sourceRows (memory : ByteMemory) (cells : ℕ) (span : MemorySpan) : List (MemoryInterval (BitVec 64)) :=
  (memory.wordPartition cells).intersecting (span.address / 8) span.pastLastCell

/-- Any in-range word of the buffer is supplied by a retained original fixed row. -/
theorem covered (memory : ByteMemory) (cells : ℕ) (span : MemorySpan) (inside : span.pastLastCell ≤ cells)
    {cell : ℕ} (read : cell ∈ span.cells) :
    ∃ row ∈ sourceRows memory cells span, row.Contains cell ∧ memory.readWord (cell * 8) = row.value := by
  obtain ⟨first,stop⟩ := (span.mem_cells_iff_range cell).mp read
  obtain ⟨r,mem,lo,hi⟩ := (memory.wordPartition cells).covers (stop.trans_le inside)
  exact ⟨r, ((memory.wordPartition cells).mem_intersecting ..).mpr ⟨mem,by omega⟩, ⟨lo,hi⟩,
    ((memory.wordPartition cells).sound mem cell ⟨lo,hi⟩).2⟩

/-- Exactly one request per constant word run inside the aligned read. -/
theorem sourceRows_length (memory : ByteMemory) (cells : ℕ) (span : MemorySpan) (inside : span.pastLastCell ≤ cells) :
    (sourceRows memory cells span).length = if span.length = 0 then 0 else
      ((memory.wordPartition cells).points.filter (fun i => span.address / 8 < i ∧ i < span.pastLastCell)).card + 1 := by
  unfold sourceRows
  split_ifs with empty
  · exact congrArg List.length ((memory.wordPartition cells).intersecting_empty (show span.pastLastCell ≤ span.address / 8 by simp [MemorySpan.pastLastCell,empty]))
  · apply (memory.wordPartition cells).intersecting_length _ inside
    unfold MemorySpan.pastLastCell
    rw [ite_eq_right empty]
    omega

/-- All active membership requests retain the physical order of their spans and rows. -/
@[expose] def requests (memory : ByteMemory) (cells : ℕ) (name : String) (spans : List MemorySpan) : List (Interaction (ZMod p)) :=
  let t := memory.wordTable (p := p) cells name
  (spans.flatMap (sourceRows memory cells)).map (fun r => t.channel.pulledValue ⟨r.encodeWords,1⟩)

/-- One active lookup per intersected run, including repeated reads of the same span. -/
theorem requests_length (memory : ByteMemory) (cells : ℕ) (name : String) (spans : List MemorySpan)
    (inside : ∀ s ∈ spans, s.pastLastCell ≤ cells) :
    (requests (p := p) memory cells name spans).length = (spans.map fun s =>
      if s.length = 0 then 0 else
        ((memory.wordPartition cells).points.filter (fun i => s.address / 8 < i ∧ i < s.pastLastCell)).card + 1).sum := by
  simp only [requests, List.length_map, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun s mem => sourceRows_length memory cells s (inside s mem)

omit [Fact p.Prime] in
/-- The padded table of the full guest word space has a representable physical row index. -/
theorem index_bound (memory : ByteMemory) (name : String) :
    (memory.wordTable (p := p) (2^45) name).height < UInt64.size := by
  rw [StaticTable.height, ByteMemory.wordTable_length]
  have bounded : (memory.wordPartition (2^45)).rows.length ≤ 2^45 := (memory.wordPartition _).length_le_limit
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ((Nat.clog_le_iff_le_pow (by decide)).mpr bounded)).trans_lt (by decide)

/-- Build the actual fixed physical provider, with its checked rows, padded height and exact
signed payout for the selected lookup rows of every span. -/
theorem funded (memory : ByteMemory) (name : String) (spans : List MemorySpan) (data : ProverData (ZMod p)) :
    let t := memory.wordTable (p := p) (2^45) name
    let reads := requests memory (2^45) name spans
    ∃ ids, t.readers? reads = some ids ∧
      let table := t.buildMembership (index_bound memory name) (fun i => ((ReaderCounts.counts ids)[i] : ZMod p)) data
      table.Constraints ∧ table.Guarantees ∧ table.length = t.height ∧
        LogUpBalanced (table.interactionsWith t.channel.toRaw ++ reads) := by
  intro t reads
  apply t.fromReaders (index_bound memory name) reads _ data
  intro interaction member
  obtain ⟨r,found,rfl⟩ := List.mem_map.mp member
  obtain ⟨span,_,included⟩ := List.mem_flatMap.mp found
  have original := (((memory.wordPartition (2^45)).mem_intersecting _ _ r).mp included).1
  exact Or.inr ⟨⟨r.encodeWords,1⟩,rfl,(memory.wordTable_spec ..).mpr ⟨r,original,rfl⟩,rfl⟩

/-- The fixed rows contribute one occurrence each even when their multiplicity is zero. -/
theorem ledger_length (memory : ByteMemory) (name : String) (spans : List MemorySpan)
    (inside : ∀ s ∈ spans, s.pastLastCell ≤ 2^45)
    (data : ProverData (ZMod p)) (counts : Fin (memory.wordTable (p := p) (2^45) name).height → ZMod p) :
    let t := memory.wordTable (p := p) (2^45) name
    let table := t.buildMembership (index_bound memory name) counts data
    (table.interactionsWith t.channel.toRaw ++ requests memory (2^45) name spans).length =
      t.height + (spans.map fun s => if s.length = 0 then 0 else
        ((memory.wordPartition (2^45)).points.filter (fun i => s.address / 8 < i ∧ i < s.pastLastCell)).card + 1).sum := by
  intro t table
  rw [List.length_append, requests_length memory (2^45) name spans inside,
    show table.interactionsWith t.channel.toRaw = _ from t.buildMembership_interactions _ counts data,
    List.length_ofFn]

end SP1Clean.TraceGen.WordIntervalReads
