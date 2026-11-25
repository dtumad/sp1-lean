import SP1Clean.Export.CheckedLedger
import SP1Clean.Proofs.Completeness.WritePacketAssembly

/-! # Complete physical read, header and cursor ledgers of a WRITE packet batch

All reads share one probe table. The packet and word consumers pad independently, and
each span and word contributes both ends of its cursor edge, including on disabled rows.
-/

namespace SP1Clean.Export.WritePacketReadCapacity

open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard WitnessGeneration

private abbrev F := ZMod SP1Prime

private theorem checked {xs : List (Interaction F)} {n : Nat} (size : xs.length = n)
    (small : n < SP1Prime) (paid : LogUpBalanced xs) : CheckedLedger xs n := by
  have fit : (Balance.logUp (F := F)).fits xs.length := by
    simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n,size] using small
  exact ⟨size,paid,fit,Balance.logUp.balancedInteractions_of_balanced _ fit paid⟩

/-- Funding an arbitrary physical ordering of the genuine packet reads pays all three
protocols. The exact counts include both sides and every zero-weight occurrence. -/
theorem compiled {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData F) (inputs : List (WriteProbe.Inputs F)) :
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    (inputs.map WriteProbe.Inputs.read).Perm ((WriteBuffer.readDemand batch).map Prod.snd) →
    ∀ hq hp hs hw,
      let probe := WriteProbe.table inputs data hq
      let packet := WritePacket.table (batch.map (fun r => WritePacket.fromHeader r.span.header)) data hp
      let spans := WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hs
      let words := WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw
      let calls := demandHeight packets.length
      let cells := demandHeight (WriteObservations.wordProbes packets)
      let probes := demandHeight (WriteObservations.wordProbes packets + packets.length)
      CheckedLedger (probe.interactionsWith WriteProbe.readChannel.toRaw ++ packet.interactionsWith WriteProbe.readChannel.toRaw ++
        words.interactionsWith WriteProbe.readChannel.toRaw) (probes + calls + cells) ∧
      CheckedLedger (packet.interactionsWith WritePacket.channel.toRaw ++ spans.interactionsWith WritePacket.channel.toRaw) (calls + calls) ∧
      CheckedLedger (spans.interactionsWith WriteBuffer.channel.toRaw ++ words.interactionsWith WriteBuffer.channel.toRaw) (2 * (calls + cells)) := by
  intro batch emitted hq hp hs hw probe packet spans words calls cells probes
  have packetsLen : batch.length = packets.length :=
    (WriteBuffer.packetRows_length collected).trans (WriteObservations.packets_length collected).symm
  have wordLen := WriteBuffer.packetRows_words (p := SP1Prime) collected
  have inputLen : inputs.length = WriteObservations.wordProbes packets + packets.length :=
    (show inputs.length = (WriteBuffer.readDemand batch).length by simpa only [List.length_map] using emitted.length_eq).trans
      (WriteBuffer.readDemand_length collected)
  have ticks := run.2.2.1 .ticks
  rw [run.1.2.resources_ticks] at ticks
  obtain ⟨n,w,_,q⟩ := WriteObservations.packets_native_bound run.1.2 collected ticks (run.2.2.1 .readBytes)
  have hc : calls ≤ 2^16 := demandHeight_le_pow (by omega)
  have hcels : cells ≤ 2^28 := demandHeight_le_pow (by omega)
  have clocks := WritePacket.batch_clocks run collected
  have all := WriteBuffer.packetRows_valid run collected
  refine ⟨checked ?_ ?_ (WritePacket.probe_packet_words_balanced batch clocks inputs emitted data hq hp hw),
    checked ?_ ?_ (WritePacket.packet_span_balanced batch clocks data hp hs),
    checked ?_ ?_ (WriteBuffer.batch_cursor batch all data hs hw)⟩
  · simp only [probe,packet,words,probes,calls,cells,WriteProbe.table_reads,WritePacket.table_reads,
      WriteBuffer.wordTable_reads,← List.map_eq_flatMap,List.length_append,List.length_map,WriteProbe.physicalInputs_length,
      guardedRows_length,inputLen,packetsLen,batch,wordLen]
  · change probes ≤ 2^28 at q
    exact (Nat.add_le_add (Nat.add_le_add q hc) hcels).trans_lt (by decide)
  · simp only [packet,spans,calls,WritePacket.table_headers,WriteBuffer.spanTable_headers,← List.map_eq_flatMap,
      List.length_append,List.length_map,guardedRows_length,packetsLen]
  · exact (Nat.add_le_add hc hc).trans_lt (by decide)
  · simp only [spans,words,calls,cells,WriteBuffer.spanTable_cursors,WriteBuffer.wordTable_cursors,
      List.length_append,List.length_flatMap,WriteBuffer.spanCursors,WriteBuffer.wordCursors,List.length_cons,List.length_nil,
      List.map_const',List.sum_replicate,smul_eq_mul,guardedRows_length,List.length_map,packetsLen,batch,wordLen]
    omega
  · exact (Nat.mul_le_mul_left 2 (Nat.add_le_add hc hcels)).trans_lt (by decide)

end SP1Clean.Export.WritePacketReadCapacity
