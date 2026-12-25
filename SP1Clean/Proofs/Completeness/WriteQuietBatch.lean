module

public import SP1Clean.Proofs.Completeness.WritePacketWordSpan
public import SP1Clean.Proofs.Completeness.WriteQuietRows

/-! # A physical table for the untouched regions of all actual WRITE buffers

The compiler prepares the fixed partition, the touched partition and the ordered rank
array once per shard. Every opening pays a fixed read and a gap read. Its weight covers
the aligned words in that region at the packet's own cut.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard
open WriteBuffer.PacketRows (footprint)
open WriteBuffer (footprint_of_packet)

variable {p : ℕ} [Fact p.Prime]

/-- Compile the packets in execution order, retaining independent occurrences even when
two packets select exactly the same source interval. -/
@[expose] def packetOpenings (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) : List (PacketOpening (ZMod p)) :=
  let quiet := (QuietWordIntervals.partition memory (2^45) touched).rows
  let fixed := (memory.wordPartition (2^45)).rows
  packets.flatMap fun packet => (QuietWordIntervals.openingsFromRows quiet (footprint packet)).flatMap fun span =>
    (MemoryInterval.intersectingRows fixed (span.address / 8) span.pastLastCell).map
      (compiledOpening keys packet.span.header.clock span)

/-- One weighted supply row per actual opening. The same openings drive the probe table. -/
@[expose] def inputs (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) : List (Inputs (ZMod p)) :=
  (packetOpenings memory touched keys packets).map PacketOpening.supply

private theorem inputs_eq (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) :
    inputs memory touched keys packets = packets.flatMap fun packet =>
      (QuietWordIntervals.openings memory (2^45) touched (footprint packet)).flatMap fun s =>
        (WordIntervalReads.sourceRows memory (2^45) s).map (fun original =>
          (compiledOpening keys packet.span.header.clock s original).supply) := by
  simp only [inputs,packetOpenings,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

/-- The actual compiled openings select authenticated original source words. -/
theorem inputs_source (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) {r : Inputs (ZMod p)} (used : r ∈ inputs memory touched keys packets) :
    (source memory).Spec r.1.source := by
  rw [inputs_eq] at used
  obtain ⟨packet,_,fromPacket⟩ := List.mem_flatMap.mp used
  obtain ⟨s,_,selected⟩ := List.mem_flatMap.mp fromPacket
  obtain ⟨original,found,rfl⟩ := List.mem_map.mp selected
  exact (memory.wordTable_spec ..).mpr ⟨original,(List.mem_filter.mp found).1,rfl⟩

/-- The fixed table that pays the compiled opening table's actual lookup traffic. The
compiler selects the original rows itself, including when several packets share a row. -/
theorem inputs_source_funded [Fact (2^17 < p)] (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) (data : ProverData (ZMod p)) (height) :
    let rows := inputs memory touched keys packets
    let t := source (p := p) memory
    let reads := (table memory rows data height).interactionsWith t.channel.toRaw
    ∃ ids, t.readers? reads = some ids ∧
      let fixed := t.buildMembership (WordIntervalReads.index_bound memory _) (fun i => ((ReaderCounts.counts ids)[i] : ZMod p)) data
      fixed.Constraints ∧ fixed.Guarantees ∧
        (fixed.interactionsWith t.channel.toRaw ++ reads).length = t.height + WitnessGeneration.demandHeight rows.length ∧
        LogUpBalanced (fixed.interactionsWith t.channel.toRaw ++ reads) :=
  source_funded memory _ (fun _ hr => inputs_source memory touched keys packets hr) data height

/-- The constructor emits exactly one row per clipped quiet span. -/
theorem inputs_length (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) :
    (inputs memory touched keys packets).length =
      (packets.flatMap fun packet => QuietWordIntervals.openings memory (2^45) touched (footprint packet)).length := by
  rw [inputs_eq,List.length_flatMap,List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro packet _
  let spans := QuietWordIntervals.openings memory (2^45) touched (footprint packet)
  rw [List.length_flatMap]
  have one (s : MemorySpan) (inside : s ∈ spans) :
      ((WordIntervalReads.sourceRows memory (2^45) s).map (fun original =>
        (compiledOpening keys packet.span.header.clock s original).supply)).length = 1 :=
    (List.length_map ..).trans (QuietWordIntervals.opening_length _ _ _ _ inside)
  change (spans.map _).sum = spans.length
  rw [List.map_congr_left (g := fun _ => (1 : ℕ)) one,List.map_const',List.sum_replicate_nat,Nat.mul_one]

/-- The signed supply weights are the exact word counts of the selected spans in packet order. -/
theorem inputs_weights (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) :
    (inputs memory touched keys packets).map Prod.snd =
      ((packets.map footprint).flatMap (QuietWordIntervals.openings memory (2^45) touched)).map
        (fun s => ((s.pastLastCell - s.address / 8 : ℕ) : ZMod p)) := by
  rw [inputs_eq,List.flatMap_map,List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro packet _
  rw [List.map_flatMap,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro s used
  obtain ⟨original,_,single,_,_⟩ := QuietWordIntervals.opening_source memory (2^45) touched (footprint packet) used
  rw [single]
  rfl

/-- The table grows with occupied quiet spans and never exceeds the number of real word
reads. In particular empty packets, repetitions and unaligned zero-length reads use their
released cursor interval. -/
theorem inputs_le_words [Fact (2^17 < p)] {limits : ResourceLimits} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent} {packets : List WriteObservations.Packet}
    (run : AdmissibleExecution limits p image source target events)
    (collected : WriteObservations.packets? (policy p image) image.program source.realize events = some packets)
    (touched : Finset ℕ) (keys : Array ℕ) :
    (inputs source.sail.memory touched keys (WriteBuffer.packetRows (p := p) events packets)).length ≤
      WriteObservations.wordProbes packets := by
  rw [inputs_length,← WriteBuffer.packetRows_words (p := p) collected,List.length_flatMap,List.length_flatMap]
  apply List.sum_le_sum
  intro packet member
  obtain ⟨_,bound,length⟩ := footprint_of_packet run collected member
  have count := QuietWordIntervals.openings_length_le source.sail.memory (2^45) touched (footprint packet) bound
  apply count.trans
  unfold MemorySpan.pastLastCell
  have aligned : (footprint packet).address % 8 = 0 := by simp [footprint]
  split <;> omega

/-- The actual compiled table at its scheduled height, with every local constraint,
guarantee and original gap identity proved from the execution and the compiler outputs. -/
theorem compiled_table {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let terminals := SparseBoundary.terminals source.sail.memorySnapshot stream (SparseBoundary.registerRequests (!batch.isEmpty)) data hint
    let rows := inputs source.sail.memory (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray batch
    let height := WitnessGeneration.demandHeight rows.length
    ∃ fits : height ≤ UInt64.size, height ≤ 2^28 ∧
      (table source.sail.memory rows data fits).Constraints ∧ (table source.sail.memory rows data fits).Guarantees ∧
      (table source.sail.memory rows data fits).length = height ∧
      ∀ r ∈ rows, Word.isU64 r.1.previous ∧ Word.isU64 r.1.current ∧
        SparseBoundary.HasEdge 0 terminals (r.1.previous.toNat,r.1.current.toNat) := by
  intro stream batch terminals rows height
  have ticks := run.2.2.1 .ticks
  rw [run.1.2.resources_ticks] at ticks
  have words := (WriteObservations.packets_native_bound run.1.2 collected ticks (run.2.2.1 .readBytes)).2.1
  have count := inputs_le_words run collected (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray
  have small : height ≤ 2^28 := WitnessGeneration.demandHeight_le_pow (count.trans (by omega))
  have fits := small.trans (by decide : 2^28 ≤ UInt64.size)
  have all (r : Inputs SP1Field) (inside : r ∈ rows) :
      (QuietOpening.source source.sail.memory).Spec r.1.source ∧ QuietRange.Spec r.1 ∧
        Word.isU64 r.1.previous ∧ Word.isU64 r.1.current ∧ SparseBoundary.HasEdge 0 terminals (r.1.previous.toNat,r.1.current.toNat) := by
    change r ∈ inputs _ _ _ batch at inside
    rw [inputs_eq] at inside
    obtain ⟨packet,member,fromPacket⟩ := List.mem_flatMap.mp inside
    obtain ⟨s,used,selected⟩ := List.mem_flatMap.mp fromPacket
    obtain ⟨original,found,rfl⟩ := List.mem_map.mp selected
    exact compiledOpening_valid source.sail.memorySnapshot stream (MixedMemoryHistory.addresses_in_layout run routed)
      (!batch.isEmpty) data hint packet.span.header.clock (footprint packet) (footprint_of_packet run collected member).1 used found
  have valid := table_valid source.sail.memory rows data fits (fun r hr => by
    obtain ⟨mem,geometry,lo,hi,_⟩ := all r hr
    exact ⟨mem,geometry,lo,hi⟩)
  refine ⟨fits,small,valid.1,valid.2,?_,fun r hr => (all r hr).2.2⟩
  exact (List.length_map ..).trans (WitnessGeneration.guardedRows_length rows)

end SP1Clean.WriteProbe.QuietOpening
