module

public import SP1Clean.Proofs.Completeness.WriteQuietBatch

/-! # The quiet word probes of a complete execution

Both physical tables consume projections of the same ordered packet openings. Their
read demand is exactly the untouched part of the released word walk at each packet clock.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard
open WriteBuffer.PacketRows (footprint)

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Expanding the compiler's actual openings gives exactly the untouched cell occurrences,
tagged with each packet's incoming clock even for repeated buffers. -/
theorem packetOpenings_cells (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) (bounded : ∀ q ∈ packets, (footprint q).pastLastCell ≤ 2^45) :
    ((packetOpenings memory touched keys packets).flatMap (fun o => o.span.cells.map (o.clock,·))).Perm
      (packets.flatMap fun q => ((footprint q).cells.filter fun i => decide (i ∉ touched)).map (q.span.header.clock,·)) := by
  rw [packetOpenings,List.flatMap_assoc]
  apply List.Perm.flatMap_left
  intro q member
  let spans := QuietWordIntervals.openings memory (2^45) touched (footprint q)
  change ((spans.flatMap fun s => (WordIntervalReads.sourceRows memory (2^45) s).map
    (compiledOpening keys q.span.header.clock s)).flatMap _).Perm _
  rw [List.flatMap_assoc]
  apply List.Perm.trans _ ((QuietWordIntervals.opening_cells memory (2^45) touched (footprint q) (bounded q member)).map (q.span.header.clock,·))
  rw [List.map_flatMap]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro span used
  obtain ⟨original,_,single,_,_⟩ := QuietWordIntervals.opening_source memory (2^45) touched (footprint q) used
  rw [single,List.map_singleton,List.flatMap_singleton]
  rfl

/-- The exact number of active probe rows is the number of untouched word occurrences
in the actual packets. In particular the table has no row for an untouched word outside a request. -/
theorem probes_length (memory : ByteMemory) (touched : Finset ℕ) (keys : Array ℕ)
    (packets : List (WriteBuffer.PacketRows (ZMod p))) (bounded : ∀ q ∈ packets, (footprint q).pastLastCell ≤ 2^45) :
    ((packetOpenings memory touched keys packets).flatMap PacketOpening.probes).length =
      (packets.flatMap fun q => (footprint q).cells.filter fun i => decide (i ∉ touched)).length := by
  have length := (packetOpenings_cells memory touched keys packets bounded).length_eq
  simpa only [List.length_flatMap,List.length_map,PacketOpening.probes] using length

/-- Every quiet read occupies one of the original released word positions. -/
theorem probes_le_words [Fact (2^17 < p)] {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} {packets : List WriteObservations.Packet} (run : AdmissibleExecution limits p image source target events)
    (collected : WriteObservations.packets? (policy p image) image.program source.realize events = some packets)
    (touched : Finset ℕ) (keys : Array ℕ) :
    ((packetOpenings source.sail.memory touched keys (WriteBuffer.packetRows (p := p) events packets)).flatMap PacketOpening.probes).length ≤
      WriteObservations.wordProbes packets := by
  rw [probes_length _ _ _ _ (fun q h => (WriteBuffer.footprint_of_packet run collected h).2.1),
    ← WriteBuffer.packetRows_words (p := p) collected,List.length_flatMap,List.length_flatMap]
  apply List.sum_le_sum
  intro q used
  have width := congrArg List.length (WriteBuffer.footprint_keys run collected used)
  simp only [List.length_map] at width
  exact (List.length_filter_le ..).trans width.ge

/-- Real packet openings supply honest probes whose ordered receipts are precisely their
source words at the original packet clock. The bounds come from the executed word walk. -/
theorem packetOpening_reads {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let terminals := SparseBoundary.terminals source.sail.memorySnapshot stream (SparseBoundary.registerRequests (!batch.isEmpty)) data hint
    let openings := packetOpenings source.sail.memory (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray batch
    ∀ o ∈ openings, (∀ q ∈ o.probes, WriteProbe.ProverAssumptions q) ∧
      o.probes.map WriteProbe.Inputs.read = o.span.cells.map (fun i =>
        WriteProbe.Read.mk (Address.ofNat (8 * i)) o.clock (Word.ofBitVec64 (source.sail.memory.readWord (8 * i)))) := by
  intro stream batch terminals openings o used
  obtain ⟨packet,real,selected⟩ := List.mem_flatMap.mp used
  obtain ⟨s,clipped,original⟩ := List.mem_flatMap.mp selected
  obtain ⟨r,found,rfl⟩ := List.mem_map.mp original
  have well := compiledOpening_valid source.sail.memorySnapshot stream (MixedMemoryHistory.addresses_in_layout run routed)
    (!batch.isEmpty) data hint packet.span.header.clock (footprint packet) (WriteBuffer.footprint_of_packet run collected real).1 clipped found
  have time : Address.Bounded packet.span.header.clock := by
    obtain ⟨cut,call,current,frontier,len,words,_,_,_,_,_,rfl⟩ := WriteBuffer.packetRows_member run collected real
    exact Address.bounded_ofNat _
  obtain ⟨aligned,_,nonempty,_,bounded,_⟩ := QuietWordIntervals.opening_geometry _ _ _ _ clipped
  let opening := compiledOpening (terminals.map SparseBoundary.Terminal.key).toArray packet.span.header.clock s r
  have first : Address.toNat opening.range.firstKey = 8 * (s.address / 8) := by
    change Address.toNat (Address.ofNat (p := SP1Prime) s.address) = _
    rw [Address.toNat_ofNat _ (by omega)]
    omega
  have last : Address.toNat opening.range.lastKey = (s.pastLastCell-1)*8 := Address.toNat_ofNat _ (by omega)
  exact ⟨opening.probes_honest well.2.1 ((source.sail.memory.wordTable_bounds _ _ well.1).2.2) time first last,
    opening.probe_receipts source.sail.memory well.1 well.2.1 time first last⟩

/-- The physical probe table is complete under the native resource limits and consumes
the exact weighted versions published by the physical opening table on the same execution. -/
theorem compiled_probes {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let terminals := SparseBoundary.terminals source.sail.memorySnapshot stream (SparseBoundary.registerRequests (!batch.isEmpty)) data hint
    let openings := packetOpenings source.sail.memory (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray batch
    let rows := openings.map PacketOpening.supply
    let queries := openings.flatMap PacketOpening.probes
    ∃ (hs : WitnessGeneration.demandHeight rows.length ≤ UInt64.size) (hq : WitnessGeneration.demandHeight queries.length ≤ UInt64.size),
      WitnessGeneration.demandHeight queries.length ≤ 2^28 ∧
      (WriteProbe.table queries data hq).Constraints ∧ (WriteProbe.table queries data hq).Guarantees ∧
      let traffic := (table source.sail.memory rows data hs).interactionsWith versionChannel.toRaw ++
        (WriteProbe.table queries data hq).interactionsWith versionChannel.toRaw
      traffic.length = WitnessGeneration.demandHeight rows.length + WitnessGeneration.demandHeight queries.length ∧ LogUpBalanced traffic := by
  intro stream batch terminals openings rows queries
  obtain ⟨hs,_⟩ := compiled_table run routed collected data hint
  have ticks := run.2.2.1 .ticks
  rw [run.1.2.resources_ticks] at ticks
  have wordBound := (WriteObservations.packets_native_bound run.1.2 collected ticks (run.2.2.1 .readBytes)).2.1
  have count := probes_le_words run collected (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray
  have small : WitnessGeneration.demandHeight queries.length ≤ 2^28 := WitnessGeneration.demandHeight_le_pow (count.trans (by omega))
  have hq := small.trans (by decide : 2^28 ≤ UInt64.size)
  have honest (q : WriteProbe.Inputs SP1Field) (inside : q ∈ queries) : WriteProbe.ProverAssumptions q := by
    obtain ⟨o,used,probe⟩ := List.mem_flatMap.mp inside
    exact (packetOpening_reads run routed collected data hint o used).1 q probe
  obtain ⟨valid,guarantees⟩ := WriteProbe.table_complete honest data hq
  exact ⟨hs,hq,small,valid,guarantees,PacketOpening.versions_funded source.sail.memory openings data hs hq⟩

end SP1Clean.WriteProbe.QuietOpening
