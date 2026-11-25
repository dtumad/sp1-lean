import SP1Clean.Export.InstalledFixedPreset
import SP1Clean.Export.WriteByteConsumers
import SP1Clean.Proofs.Completeness.WriteQuietByteCost
import SP1Clean.Proofs.Completeness.WriteQuietProbeBatch

/-! # Paid physical ledgers for the untouched words of a native WRITE

The endpoint byte budget bounds the padded word source. Actual packet reads bound both
the opening table and its word-probe clients. The counts include all physical padding.
-/

namespace SP1Clean.Export.WriteQuietCapacity

open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard WriteProbe WriteProbe.QuietOpening
private abbrev F := ZMod SP1Prime

/-- The eight arithmetic reads of each opening can enter the shared Byte provider's
actual demand list. Every active request has a servable payload. -/
theorem byte_readers (memory : ByteMemory) (rows : List (QuietOpening.Inputs F)) (data : ProverData F) (height)
    (checked : (QuietOpening.table memory rows data height).Constraints)
    (guarantees : (QuietOpening.table memory rows data height).Guarantees) :
    WriteByteConsumers.Reads ((QuietOpening.table memory rows data height).interactionsWith Channels.byteChannel.toRaw) := by
  let t := QuietOpening.table memory rows data height
  apply WriteByteConsumers.of_table t _ guarantees (QuietOpening.byte_direction memory)
  intro row member
  apply Operations.requirements_of_not_mem _ _ _ (t.component.inChannelsOrRequirements_of_constraints _ (checked row member)) _
  change Channels.byteChannel.toRaw ∉ [(WriteProbe.versionChannel (p := SP1Prime)).toRaw]
  simp only [List.mem_singleton]
  exact fun eq => Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq)

/-- The same endpoint support that pays for byte runs also pays for the fixed aligned-word
source, even when several nonzero bytes fall in one word. -/
theorem source_height {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).height ≤ 2^30 := by
  let mem := ctx.source.sail.memory
  have units : (mem.wordSupport (2^45)).card ≤ (mem.supportBelow NativeLayout.sailMemory.upper).card :=
    Finset.card_image_le
  have bound := run.endpoint_change_count (endpoint := ctx.source) preset.2.2.2.2.2.2.2.2.2.1 (by simp)
  have raw := mem.wordPartition_length_le (2^45)
  have rows : (mem.wordPartition (2^45)).rows.length ≤ 2^30 := by
    change 2 * (mem.supportBelow NativeLayout.sailMemory.upper).card + 1 ≤ 2^30 at bound
    omega
  rw [StaticTable.height,QuietOpening.source,ByteMemory.wordTable_length]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) ((Nat.clog_le_iff_le_pow (by decide)).mpr rows)

/-- The actual fixed-source ledger passes the field size test. The opening versions and
their quiet clients jointly fit as well, with their independent padded heights. -/
theorem compiled_private_fit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (data : ProverData F) (hint : ProverHint F) :
    let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let terminals := SparseBoundary.terminals ctx.source.sail.memorySnapshot stream (SparseBoundary.registerRequests (!batch.isEmpty)) data hint
    let openings := packetOpenings ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray batch
    let rows := openings.map PacketOpening.supply
    let queries := openings.flatMap PacketOpening.probes
    let src := QuietOpening.source ctx.source.sail.memory
    ∃ (hs : WitnessGeneration.demandHeight rows.length ≤ UInt64.size) (hq : WitnessGeneration.demandHeight queries.length ≤ UInt64.size),
      let t := QuietOpening.table ctx.source.sail.memory rows data hs
      let reads := t.interactionsWith src.channel.toRaw
      ∃ ids, src.readers? reads = some ids ∧
        let fixed := src.buildMembership (WordIntervalReads.index_bound ctx.source.sail.memory _) (fun i => ((ReaderCounts.counts ids)[i] : F)) data
        let sourceTraffic := fixed.interactionsWith src.channel.toRaw ++ reads
        let versionTraffic := t.interactionsWith versionChannel.toRaw ++ (WriteProbe.table queries data hq).interactionsWith versionChannel.toRaw
        fixed.Constraints ∧ fixed.Guarantees ∧ sourceTraffic.length < SP1Prime ∧ LogUpBalanced sourceTraffic ∧
          versionTraffic.length < SP1Prime ∧ LogUpBalanced versionTraffic := by
  intro stream batch terminals openings rows queries src
  have native := run.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)
  obtain ⟨hs,small,_⟩ := compiled_table native routed collected data hint
  obtain ⟨_,hq,short,_,_,versionCount,versionPaid⟩ := compiled_probes native routed collected data hint
  obtain ⟨ids,selected,checked,guarantees,sourceCount,sourcePaid⟩ := inputs_source_funded ctx.source.sail.memory
    (QuietWordIntervals.touchedCells stream) (terminals.map SparseBoundary.Terminal.key).toArray batch data hs
  have bounded := source_height run preset
  refine ⟨hs,hq,ids,selected,checked,guarantees,?_,sourcePaid,?_,versionPaid⟩
  · exact sourceCount.le.trans_lt ((Nat.add_le_add bounded small).trans_lt (by decide))
  · exact versionCount.le.trans_lt ((Nat.add_le_add small short).trans_lt (by decide))

end SP1Clean.Export.WriteQuietCapacity
