import SP1Clean.Proofs.Completeness.WriteQuietGap
import SP1Clean.Proofs.Completeness.WriteQuietOpeningTable
import SP1Clean.Proofs.Completeness.WriteBufferBatch

/-! # Funding untouched regions of native WRITE packets

The packet's physical first and stop cursors determine the exact read footprint. The
compiler clips it at original Memory touches and source-word changes, and selects the
two genuine original ranks around each resulting opening.
-/

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Semantics Machine TraceGen Soundness.Target FormalModel.Shard

variable {p : ℕ} [Fact p.Prime]

/-- The aligned bytes fetched by the real word walk, including an aligned word for an
unaligned zero-length slice. The stop cursor may equal the end of guest memory. -/
def footprint (packet : WriteBuffer.PacketRows (ZMod p)) : MemorySpan :=
  let first := Address.toNat packet.span.first
  let stop := Address.toNat packet.span.stop
  ⟨first * 8, (stop - first) * 8⟩

/-- Every real packet opens precisely the words charged by its released buffer walk. -/
theorem footprint_of_packet [Fact (2^17 < p)] {limits : ResourceLimits} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent} {packets : List WriteObservations.Packet}
    (run : AdmissibleExecution limits p image source target events)
    (collected : WriteObservations.packets? (policy p image) image.program source.realize events = some packets)
    {packet : WriteBuffer.PacketRows (ZMod p)} (member : packet ∈ WriteBuffer.packetRows events packets) :
    2^16 ≤ (footprint packet).address / 8 * 8 ∧ (footprint packet).pastLastCell ≤ 2^45 ∧
      (footprint packet).length = packet.steps.length * 8 := by
  obtain ⟨cut,call,current,_,len,words,_,_,_,_,read,rfl⟩ := WriteBuffer.packetRows_member run collected member
  let packet := WriteBuffer.makePacketRows (p := p) (cut,call) (len,words)
  have valid : packet.span.Valid := (WriteBuffer.rows_of_read (p := p) read call.clock).1.1
  obtain ⟨_,_,_,guest,finish,bounded,_,_,first,stop⟩ := valid
  obtain ⟨_,_,_,_,count,_⟩ := WriteObservations.read?_eq_some_iff.mp read
  have addr : packet.span.header.address.toNat = call.arg2.toNat := by
    change (bitVecToWord (p := p) call.arg2).toNat = _
    rw [← Word.toBitVec64_toNat (isU64_bitVecToWord _),toBitVec64_bitVecToWord]
  have size : packet.span.header.length.toNat = len.toNat := by
    change (bitVecToWord (p := p) len).toNat = _
    rw [← Word.toBitVec64_toNat (isU64_bitVecToWord _),toBitVec64_bitVecToWord]
  have steps : packet.steps.length = words.length := by simp [packet,WriteBuffer.makePacketRows,WriteBuffer.wordSteps]
  rw [addr,size] at stop finish
  rw [addr] at first guest
  change 2^16 ≤ (footprint packet).address / 8 * 8 ∧ (footprint packet).pastLastCell ≤ 2^45 ∧
    (footprint packet).length = packet.steps.length * 8
  simp only [footprint,MemorySpan.pastLastCell,first,stop,Nat.mul_div_cancel _ (by decide : 0 < 8)]
  change words.length = (call.arg2.toNat % 8 + len.toNat + 7) / 8 at count
  rw [steps]
  split <;> omega

/-- Construct the checked row from the source interval and the adjacent original ranks.
The supply weight counts every aligned read inside this opening. -/
def compiledInput (keys : Array ℕ) (span : MemorySpan) (original : MemoryInterval (BitVec 64)) : Inputs (ZMod p) :=
  let edge := SparseBoundary.gapAt keys (SparseBoundary.gapPosition keys span.address).position
  (⟨SparseBoundary.cursor edge.1, SparseBoundary.cursor edge.2, original.encodeWords,
    Address.ofNat span.address, Address.ofNat ((span.pastLastCell - 1) * 8)⟩,
    (span.pastLastCell - span.address / 8 : ℕ))

variable [Fact (2^25 < p)]
local instance : Fact (2^17 < p) := ⟨by have := Fact.out (p := 2^25 < p); omega⟩

/-- Compiling a selected opening discharges every prover assumption of its physical table
and identifies the exact original register, RAM or terminal edge used by the gap lookup. -/
theorem compiledInput_valid (snapshot : MemorySnapshot) (stream : List MemoryHistoryAccess)
    (layout : MemoryAddressesInLayout stream) (needsLength : Bool)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p))
    (buffer : MemorySpan) (guest : 2^16 ≤ buffer.address / 8 * 8) {s : MemorySpan}
    (used : s ∈ QuietWordIntervals.openings snapshot.memory (2^45) (QuietWordIntervals.touchedCells stream) buffer)
    {original : MemoryInterval (BitVec 64)} (selected : original ∈ WordIntervalReads.sourceRows snapshot.memory (2^45) s) :
    let rows := SparseBoundary.terminals snapshot stream (SparseBoundary.registerRequests needsLength) data hint
    let keys := (rows.map SparseBoundary.Terminal.key).toArray
    let input := (compiledInput (p := p) keys s original).1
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
