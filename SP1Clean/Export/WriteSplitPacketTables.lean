module

public import SP1Clean.Export.WriteSplitProbeTables
public import SP1Clean.Export.WritePacketReadCapacity
import SP1Clean.Export.WriteSplitSourceLedgers

/-! # Compiling the complete WRITE read block from a released execution

Untouched RAM words share interval openings. The other reads use temporal predecessors.
One probe table serves the original packet, span and word consumers. Their three complete
channel ledgers keep the exact padded occurrence counts, including every disabled row.
-/

public section

open Clean

namespace SP1Clean.Export.WriteMixedSourceTables

open Circuit Air.Flat Semantics Machine TraceGen Soundness FormalModel.Shard WitnessGeneration
open WriteBuffer WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary

/-- A released mixed execution constructs the two suppliers, the joint probe and all three packet
consumers. All five read protocols have their exact physical sizes, field fit, signed balance
and matching occurrences. -/
theorem split_packet_tables {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    ∃ (mixed : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed),
      ∃ packets, WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets ∧
        let stream := MixedMemoryHistory.stream image source events mixed
        let touched := QuietWordIntervals.touchedCells stream
        let batch := packetRows (p := SP1Prime) events packets
        let keys := registerRequests (!batch.isEmpty)
        let terminals := SparseBoundary.terminals source.sail.memorySnapshot stream keys data hint
        let openings := QuietOpening.packetOpenings source.sail.memory touched (terminals.map Terminal.key).toArray batch
        let original := sourcesForKeys run routed data hint keys
        let physical := Counted.live (records original)
        ∃ requests, Counted.route? physical (batch.flatMap (PacketRows.pointReads touched)) = some requests ∧
          ∃ hs ho hq hp hspan hw,
            let supply := Counted.table (Counted.allocated physical requests) data hs
            let opening := QuietOpening.table source.sail.memory (openings.map QuietOpening.PacketOpening.supply) data ho
            let inputs := Counted.probes physical requests ++ openings.flatMap QuietOpening.PacketOpening.probes
            let probe := WriteProbe.table inputs data hq
            let packet := WritePacket.table (batch.map (fun r => WritePacket.fromHeader r.span.header)) data hp
            let spans := WriteBuffer.spanTable (batch.map PacketRows.span) data hspan
            let words := WriteBuffer.wordTable (batch.flatMap PacketRows.steps) data hw
            let calls := demandHeight packets.length
            let cells := demandHeight (WriteObservations.wordProbes packets)
            let probes := demandHeight (WriteObservations.wordProbes packets + packets.length)
            (∀ t ∈ [supply, opening, probe, packet, spans, words], t.Constraints ∧ t.Guarantees) ∧
            CheckedLedger (AccessInventory.ledger original (sourcesForKeys_registered run routed data hint keys) supply)
              (demandHeight physical.length + (records original).length) ∧
            CheckedLedger (supply.interactionsWith versionChannel.toRaw ++ opening.interactionsWith versionChannel.toRaw ++
              probe.interactionsWith versionChannel.toRaw) (demandHeight physical.length + demandHeight openings.length + probes) ∧
            (inputs.map WriteProbe.Inputs.read).Perm ((readDemand batch).map Prod.snd) ∧
            CheckedLedger (probe.interactionsWith readChannel.toRaw ++ packet.interactionsWith readChannel.toRaw ++
              words.interactionsWith readChannel.toRaw) (probes + calls + cells) ∧
            CheckedLedger (packet.interactionsWith WritePacket.channel.toRaw ++ spans.interactionsWith WritePacket.channel.toRaw) (calls + calls) ∧
            CheckedLedger (spans.interactionsWith WriteBuffer.channel.toRaw ++ words.interactionsWith WriteBuffer.channel.toRaw) (2 * (calls + cells)) := by
  obtain ⟨mixed,routed,_⟩ := admissibleExecution_routeMixedRows run.1
  obtain ⟨packets,collected,hp,hspan,hw,packetC,packetG,spanC,spanG,wordC,wordG,_⟩ :=
    WritePacket.native_packet_buffer_tables run.1 data
  refine ⟨mixed,routed,packets,collected,?_⟩
  intro stream touched batch keys terminals openings original physical
  obtain ⟨requests,route,hs,ho,hq,sc,sg,oc,og,pc,pg,sourcePaid,versionPaid,emitted,_,small⟩ :=
    split_probe_tables run routed collected data hint
  refine ⟨requests,route,hs,ho,hq,hp,hspan,hw,?_⟩
  intro supply opening inputs probe packet spans words calls cells probes
  let opens := openings.map QuietOpening.PacketOpening.supply
  obtain ⟨_,openBound,_⟩ := QuietOpening.compiled_table run.1 routed collected data hint
  obtain ⟨checkedSource,checkedVersions⟩ := checked_point_protocols run routed (!batch.isEmpty) data hint
    opens inputs openBound small requests hs ho hq sourcePaid versionPaid
  have exactInputs : inputs.length = WriteObservations.wordProbes packets + packets.length :=
    (show inputs.length = (readDemand batch).length by simpa only [List.length_map] using emitted.length_eq).trans (readDemand_length collected)
  have count : demandHeight physical.length + demandHeight opens.length + demandHeight inputs.length =
      demandHeight physical.length + demandHeight openings.length + probes := by
    simp only [opens,List.length_map,exactInputs,probes]
  refine ⟨?_,checkedSource,count ▸ checkedVersions,emitted,
    WritePacketReadCapacity.compiled run.1 collected data inputs emitted hq hp hspan hw⟩
  intro t present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨sc,sg⟩
  · exact ⟨oc,og⟩
  · exact ⟨pc,pg⟩
  · exact ⟨packetC,packetG⟩
  · exact ⟨spanC,spanG⟩
  · exact ⟨wordC,wordG⟩

end SP1Clean.Export.WriteMixedSourceTables
