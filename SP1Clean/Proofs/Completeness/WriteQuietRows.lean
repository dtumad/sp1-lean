import SP1Clean.Proofs.Completeness.WriteQuietGap
import SP1Clean.Proofs.Completeness.WriteQuietProbes

/-! # Funding untouched regions of native WRITE packets

The compiler selects the source word and the adjacent ranks around each region of
guest memory that remains untouched throughout the shard.
-/

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Semantics Machine TraceGen Soundness.Target FormalModel.Shard

variable {p : ℕ} [Fact p.Prime]

/-- Clip the fixed source and original Memory ranks to this packet's word window. -/
def compiledOpening (keys : Array ℕ) (clock : fields 3 (ZMod p)) (span : MemorySpan)
    (original : MemoryInterval (BitVec 64)) : PacketOpening (ZMod p) :=
  let edge := SparseBoundary.gapAt keys (SparseBoundary.gapPosition keys span.address).position
  ⟨span,clock,⟨SparseBoundary.cursor edge.1, SparseBoundary.cursor edge.2, original.encodeWords,
    Address.ofNat span.address, Address.ofNat ((span.pastLastCell - 1) * 8)⟩⟩

variable [Fact (2^25 < p)]
local instance : Fact (2^17 < p) := ⟨by have := Fact.out (p := 2^25 < p); omega⟩

/-- Compiling a selected opening discharges every prover assumption of its physical table
and identifies the exact original register, RAM or terminal edge used by the gap lookup. -/
theorem compiledOpening_valid (snapshot : MemorySnapshot) (stream : List MemoryHistoryAccess)
    (layout : MemoryAddressesInLayout stream) (needsLength : Bool)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (clock : fields 3 (ZMod p)) (buffer : MemorySpan) (guest : 2^16 ≤ buffer.address / 8 * 8) {s : MemorySpan}
    (used : s ∈ QuietWordIntervals.openings snapshot.memory (2^45) (QuietWordIntervals.touchedCells stream) buffer)
    {original : MemoryInterval (BitVec 64)} (selected : original ∈ WordIntervalReads.sourceRows snapshot.memory (2^45) s) :
    let rows := SparseBoundary.terminals snapshot stream (SparseBoundary.registerRequests needsLength) data hint
    let keys := (rows.map SparseBoundary.Terminal.key).toArray
    let input := (compiledOpening keys clock s original).range
    (source snapshot.memory).Spec input.source ∧ QuietRange.Spec input ∧ Word.isU64 input.previous ∧ Word.isU64 input.current ∧
      SparseBoundary.HasEdge 0 rows (input.previous.toNat,input.current.toNat) := by
  intro rows keys input
  obtain ⟨fixed,member,single,sourceLo,sourceHi⟩ := QuietWordIntervals.opening_source _ _ _ _ used
  rw [single,List.mem_singleton] at selected
  subst fixed
  obtain ⟨aligned,bufferLo,nonempty,_,stop,_,_⟩ := QuietWordIntervals.opening_geometry _ _ _ _ used
  have ⟨originalLo,originalHi,_⟩ := (snapshot.memory.wordPartition (2^45)).bounds member
  let edge := SparseBoundary.gapAt keys (SparseBoundary.gapPosition keys s.address).position
  have bounds : ∀ k ∈ keys, k < 2^48 := by
    intro k kMem
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp kMem)
    exact (SparseBoundary.terminals_valid _ _ _ layout data hint r inside).key_lt
  have widths := SparseBoundary.gapAt_bounds keys bounds (SparseBoundary.gapPosition keys s.address).position
  have sides := SparseBoundary.gapPosition_covers keys (first := s.address) (last := (s.pastLastCell-1)*8)
    (by omega) (SparseBoundary.opening_excludes_keys snapshot stream layout needsLength data hint buffer guest used)
  have left : input.previous.toNat = edge.1 := endpoint_toNat _ widths.1
  have right : input.current.toNat = edge.2 := endpoint_toNat _ widths.2
  have first : Address.toNat input.firstKey = s.address := Address.toNat_ofNat _ (by omega)
  have last : Address.toNat input.lastKey = (s.pastLastCell - 1)*8 := Address.toNat_ofNat _ (by omega)
  have lo : input.source.lower.toNat = original.lower*8 := endpoint_toNat _ (by omega)
  have hi : input.source.upper.toNat = original.upper*8 := endpoint_toNat _ (by omega)
  refine ⟨(snapshot.memory.wordTable_spec ..).mpr ⟨original,member,rfl⟩,?_,isU64_bitVecToWord _,isU64_bitVecToWord _,?_⟩
  · refine ⟨Address.bounded_ofNat _,Address.bounded_ofNat _,?_,?_,?_,?_,?_,?_⟩
    · rw [first]; omega
    · rw [first,last]; omega
    · rw [lo,first]; omega
    · rw [hi,last]; omega
    · rw [left,first]; exact sides.1
    · rw [right,last]; exact sides.2
  · rw [left,right]
    exact SparseBoundary.gapAt_physical rows _

end SP1Clean.WriteProbe.QuietOpening
