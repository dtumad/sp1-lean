module

public import SP1Clean.Proofs.Completeness.WriteQuietProbeBatch
import SP1Clean.Proofs.Completeness.WriteQuietPacketReads

/-! # Complete quiet WRITE receipts at the original packet cuts

The compiler may group words by a shared source interval. Its actual probe outputs pay
exactly the untouched subset of the existing packet-word reads, preserving multiplicity
and the original packet clock in each complete message.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard

/-- Every emitted quiet read corresponds to a physical word in its original packet, with
the same key, clock and four value limbs. The permutation accounts for repeated receipts. -/
theorem compiled_receipts {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let touched := QuietWordIntervals.touchedCells stream
    let terminals := SparseBoundary.terminals source.sail.memorySnapshot stream (SparseBoundary.registerRequests (!batch.isEmpty)) data hint
    let openings := packetOpenings source.sail.memory touched (terminals.map SparseBoundary.Terminal.key).toArray batch
    ((openings.flatMap PacketOpening.probes).map WriteProbe.Inputs.read).Perm
      (batch.flatMap fun packet => (packet.steps.filter (fun s => decide (Address.toNat s.read.key / 8 ∉ touched))).map WriteBuffer.Step.read) := by
  intro stream batch touched terminals openings
  let fixed := WriteBuffer.cellReceipt source.sail.memory
  have emitted : (openings.flatMap PacketOpening.probes).map WriteProbe.Inputs.read =
      (openings.flatMap (fun o => o.span.cells.map (o.clock,·))).map fixed := by
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro o used
    exact (packetOpening_reads run routed collected data hint o used).2
  have perm := packetOpenings_cells source.sail.memory touched (terminals.map SparseBoundary.Terminal.key).toArray batch
    (fun q h => (WriteBuffer.footprint_of_packet run collected h).2.1)
  rw [emitted]
  apply (perm.map fixed).trans
  apply List.Perm.of_eq
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro q used
  exact (WriteBuffer.quiet_packet_receipts run routed collected used).symm

end SP1Clean.WriteProbe.QuietOpening
