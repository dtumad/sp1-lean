module

public import SP1Clean.Proofs.Completeness.WriteBufferBatch
public import SP1Clean.Semantics.Memory.MemorySpan

/-! # The exact word footprint of a released WRITE packet

The two physical cursors delimit the actual word reads, including one-past-end and
unaligned empty byte slices. The complete address projection preserves their order.
-/

public section

namespace SP1Clean.WriteBuffer

open Semantics Machine TraceGen FormalModel.Shard

variable {p : ℕ} [Fact p.Prime]

/-- The aligned bytes fetched by the real word walk, including an aligned word for an
unaligned zero-length slice. The stop cursor may equal the end of guest memory. -/
@[expose] def PacketRows.footprint (packet : PacketRows (ZMod p)) : MemorySpan :=
  let first := Address.toNat packet.span.first
  let stop := Address.toNat packet.span.stop
  ⟨first * 8, (stop - first) * 8⟩

open PacketRows (footprint)

/-- The cursor footprint of a genuine WRITE uses its original byte address and its
observed word count, including both released zero-length cases. -/
theorem footprint_of_read [Fact (2^17 < p)] {before : SailState} {call : CoreSyscallEvent}
    {len : BitVec 64} {words : List (BitVec 64)} (read : WriteObservations.read? before call = some (len,words)) (cut : ℕ) :
    footprint (WriteBuffer.makePacketRows (p := p) (cut,call) (len,words)) =
      ⟨call.arg2.toNat / 8 * 8,words.length * 8⟩ := by
  let packet := WriteBuffer.makePacketRows (p := p) (cut,call) (len,words)
  have valid : packet.span.Valid := (WriteBuffer.rows_of_read (p := p) read call.clock).1.1
  obtain ⟨_,_,_,_,_,_,_,_,first,stop⟩ := valid
  have addr : packet.span.header.address.toNat = call.arg2.toNat := by
    change (Word.ofBitVec64 (p := p) call.arg2).toNat = _
    rw [← Word.toBitVec64_toNat (Word.isU64_ofBitVec64 _),Word.toBitVec64_ofBitVec64]
  have size : packet.span.header.length.toNat = len.toNat := by
    change (Word.ofBitVec64 (p := p) len).toNat = _
    rw [← Word.toBitVec64_toNat (Word.isU64_ofBitVec64 _),Word.toBitVec64_ofBitVec64]
  rw [addr,size] at stop
  rw [addr] at first
  obtain ⟨_,_,_,_,count,_⟩ := WriteObservations.read?_eq_some_iff.mp read
  change words.length = (call.arg2.toNat % 8 + len.toNat + 7) / 8 at count
  change footprint packet = _
  simp only [footprint,first,stop,MemorySpan.mk.injEq,true_and]
  omega

private theorem aligned_end (first width : ℕ) :
    (MemorySpan.mk (first*8) (width*8)).pastLastCell = first + width := by
  dsimp only [MemorySpan.pastLastCell]
  split <;> omega

private theorem aligned_cells (first width : ℕ) :
    (MemorySpan.mk (first*8) (width*8)).cells = List.range' first width := by
  dsimp only [MemorySpan.cells]
  split
  next empty =>
    have none : width = 0 := by omega
    rw [none,List.range'_zero]
  next nonempty =>
    congr 1 <;> omega

/-- Every real packet opens precisely the words charged by its released buffer walk. -/
theorem footprint_of_packet [Fact (2^17 < p)] {limits : ResourceLimits} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent} {packets : List WriteObservations.Packet}
    (run : AdmissibleExecution limits p image source target events)
    (collected : WriteObservations.packets? (policy p image) image.program source.realize events = some packets)
    {packet : WriteBuffer.PacketRows (ZMod p)} (member : packet ∈ WriteBuffer.packetRows events packets) :
    2^16 ≤ (footprint packet).address / 8 * 8 ∧ (footprint packet).pastLastCell ≤ 2^45 ∧
      (footprint packet).length = packet.steps.length * 8 := by
  obtain ⟨cut,call,current,_,len,words,_,_,_,_,read,rfl⟩ := WriteBuffer.packetRows_member run collected member
  obtain ⟨_,_,guest,finish,count,_⟩ := WriteObservations.read?_eq_some_iff.mp read
  change words.length = (call.arg2.toNat % 8 + len.toNat + 7) / 8 at count
  rw [footprint_of_read read]
  rw [aligned_end]
  dsimp only [WriteBuffer.makePacketRows]
  simp only [WriteBuffer.wordSteps,List.length_map,List.length_zipIdx,Nat.mul_div_cancel _ (by decide : 0 < 8)]
  exact ⟨by omega,by omega,trivial⟩

/-- All physical words of a single packet retain that packet's clock. -/
theorem step_clock {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} {packets : List WriteObservations.Packet} (run : AdmissibleExecution limits p image source target events)
    (collected : WriteObservations.packets? (policy p image) image.program source.realize events = some packets)
    {packet : PacketRows (ZMod p)} (member : packet ∈ packetRows events packets)
    {step : Step (ZMod p)} (used : step ∈ packet.steps) : step.read.clock = packet.span.header.clock := by
  obtain ⟨cut,call,current,frontier,len,words,_,_,_,_,_,rfl⟩ := packetRows_member run collected member
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  rfl

/-- Projecting the actual read keys gives exactly the cells in the compiler's footprint.
Each cell in an untouched region therefore refers to a physical read at this packet's cut. -/
theorem footprint_keys [Fact (2^17 < p)] {limits : ResourceLimits} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent} {packets : List WriteObservations.Packet}
    (run : AdmissibleExecution limits p image source target events)
    (collected : WriteObservations.packets? (policy p image) image.program source.realize events = some packets)
    {packet : WriteBuffer.PacketRows (ZMod p)} (member : packet ∈ WriteBuffer.packetRows events packets) :
    packet.steps.map (fun step => Address.toNat step.read.key) = (footprint packet).cells.map (8 * ·) := by
  obtain ⟨cut,call,current,_,len,words,_,_,_,_,read,rfl⟩ := WriteBuffer.packetRows_member run collected member
  obtain ⟨_,_,_,finish,count,_⟩ := WriteObservations.read?_eq_some_iff.mp read
  change words.length = (call.arg2.toNat % 8 + len.toNat + 7) / 8 at count
  rw [footprint_of_read read]
  let first := call.arg2.toNat / 8
  change (WriteBuffer.wordSteps _ first (words.map Word.ofBitVec64)).map _ = _
  rw [WriteBuffer.wordSteps_keys _ _ _ (by rw [List.length_map]; dsimp only [first]; omega),List.length_map]
  apply congrArg (List.map (8 * ·))
  change List.range' first words.length = (MemorySpan.mk (first*8) (words.length*8)).cells
  exact (aligned_cells _ _).symm

end SP1Clean.WriteBuffer
