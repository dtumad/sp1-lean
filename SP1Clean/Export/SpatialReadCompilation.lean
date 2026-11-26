import SP1Clean.Export.SpatialResidualByteCapacity
import SP1Clean.Export.SpatialObserverByteCapacity
import SP1Clean.Export.SpatialByteReaders
import SP1Clean.Export.CumulativeCompilation
import SP1Clean.Export.SpatialCompilerHeights
import SP1Clean.Export.SpatialHintReadCapacity
import SP1Clean.Export.SpatialReadEvents
import SP1Clean.Export.SpatialReadCharges
import SP1Clean.Export.SpatialReadbackLedger
import SP1Clean.Export.SpatialOpeningRows
import SP1Clean.Export.WriteProbeCapacity
import SP1Clean.Export.WriteSplitPacketTables
import SP1Clean.Export.WriteQuietCapacity

/-! # Populating the spatial WRITE observer on a release execution

One packet block contains the five original read roles, its quiet opening and the
fixed aligned-word source. The mixed physical inventory and the packet compiler
select the same 31 publishers at their genuine positions.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteSourceRegistry
private abbrev F := ZMod SP1Prime

private theorem checked_rows (b : Block)
    (valid : ∀ t ∈ [b.point,b.opening,b.probe,b.packet,b.spans,b.words], t.Constraints ∧ t.Guarantees)
    (fixed : b.fixed.Constraints ∧ b.fixed.Guarantees) : ∀ t ∈ b.previous ++ b.added, t.Constraints ∧ t.Guarantees := by
  intro t member
  change t ∈ [b.point,b.probe,b.packet,b.spans,b.words,b.opening,b.fixed] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact fixed | apply valid; simp

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (data : ProverData F) (hint : ProverHint F)

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native),execution.1.2⟩

include collected in
private theorem generated :
    let run := release (ctx := ctx) execution preset
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let keys := registerRequests (!batch.isEmpty)
    let original := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
    ∃ b : Block, b.Certified ctx original (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) ∧
      b.FromOpenings ctx events mixed packets data hint ∧ b.spans.length = WitnessGeneration.demandHeight packets.length ∧
      b.words.length = WitnessGeneration.demandHeight (WriteObservations.wordProbes packets) := by
  intro run batch keys original
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let touched := QuietWordIntervals.touchedCells stream
  let ts := terminals ctx.source.sail.memorySnapshot stream keys data hint
  let opens := QuietOpening.packetOpenings ctx.source.sail.memory touched (ts.map Terminal.key).toArray batch
  let physical := Counted.live (records original)
  obtain ⟨m,route,pkts,collect,built⟩ := WriteMixedSourceTables.split_packet_tables run data hint
  have sameMixed := Option.some.inj (route.symm.trans routed)
  subst m
  have samePackets := Option.some.inj (collect.symm.trans collected)
  subst pkts
  obtain ⟨requests,_,hs,ho,hq,hp,hspan,hw,checked,readback,versions,emitted,reads,headers,buffer⟩ := built
  let rows := opens.map QuietOpening.PacketOpening.supply
  let opening := QuietOpening.table ctx.source.sail.memory rows data ho
  let src := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
  obtain ⟨ids,_,fixedC,fixedG,size,balanced⟩ := QuietOpening.inputs_source_funded ctx.source.sail.memory touched
    (ts.map Terminal.key).toArray batch data ho
  let fixed := src.buildMembership (WordIntervalReads.index_bound ctx.source.sail.memory _)
    (fun i => ((ReaderCounts.counts ids)[i] : F)) data
  let inputs := Counted.probes physical requests ++ opens.flatMap QuietOpening.PacketOpening.probes
  let b : Block := ⟨Counted.table (Counted.allocated physical requests) data hs,WriteProbe.table inputs data hq,
    WritePacket.table (batch.map (fun r => WritePacket.fromHeader r.span.header)) data hp,
    WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hspan,WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw,
    opening,fixed⟩
  let ht := WitnessGeneration.demandHeight
  have pointLen : b.point.length = ht physical.length := Counted.supply_height physical requests data hs
  have openingLen : b.opening.length = ht rows.length := by
    change (QuietOpening.table ctx.source.sail.memory rows data ho).table.length = _
    exact (Table.ofInputs_length (QuietOpening.component (p := SP1Prime) ctx.source.sail.memory) (WitnessGeneration.guardedRows (F := F) rows) data
      ((WitnessGeneration.guardedRows_length (F := F) rows).trans_le ho) (fun _ => trivial)).trans (WitnessGeneration.guardedRows_length (F := F) rows)
  have calls : batch.length = packets.length :=
    (WriteBuffer.packetRows_length collected).trans (WriteObservations.packets_length collected).symm
  have wordCount := WriteBuffer.packetRows_words (p := SP1Prime) collected
  have inputCount : inputs.length = WriteObservations.wordProbes packets + packets.length :=
    (show inputs.length = (WriteBuffer.readDemand batch).length by simpa only [List.length_map] using emitted.length_eq).trans
      (WriteBuffer.readDemand_length collected)
  have probeLen : b.probe.length = ht (WriteObservations.wordProbes packets + packets.length) := by
    change (WriteProbe.table inputs data hq).table.length = _
    exact (Table.ofInputs_length (WriteProbe.component (p := SP1Prime)) (WriteProbe.physicalInputs inputs) data
      ((WriteProbe.physicalInputs_length inputs).trans_le hq) (fun _ => trivial)).trans
        ((WriteProbe.physicalInputs_length inputs).trans (congrArg ht inputCount))
  have packetLen : b.packet.length = ht packets.length := by
    change (WritePacket.table _ data hp).table.length = _
    let rs := batch.map (fun r => WritePacket.fromHeader r.span.header)
    have n : rs.length = packets.length := (List.length_map ..).trans calls
    exact (Table.ofInputs_length (WritePacket.component (p := SP1Prime)) (WitnessGeneration.guardedRows (F := F) rs) data
      ((WitnessGeneration.guardedRows_length (F := F) rs).trans_le hp) (fun _ => trivial)).trans
        ((WitnessGeneration.guardedRows_length (F := F) rs).trans (congrArg ht n))
  have spanLen : b.spans.length = ht packets.length := by
    change (WriteBuffer.spanTable _ data hspan).table.length = _
    rw [WriteBuffer.spanTable_length,List.length_map,calls]
  have wordLen : b.words.length = ht (WriteObservations.wordProbes packets) := by
    change (WriteBuffer.wordTable _ data hw).table.length = _
    rw [WriteBuffer.wordTable_length]
    exact congrArg ht wordCount
  refine ⟨b,⟨rfl,rfl,checked_rows b checked ⟨fixedC,fixedG⟩,?_,?_,?_,?_,?_,?_⟩,⟨ho,rfl⟩,spanLen,wordLen⟩
  · rw [pointLen]; exact readback
  · rw [pointLen,openingLen,probeLen,show rows.length = opens.length from List.length_map ..]; exact versions
  · rw [probeLen,packetLen,wordLen]; exact reads
  · rw [packetLen,spanLen]; exact headers
  · rw [spanLen,wordLen]; exact buffer
  · have short := WriteQuietCapacity.source_height execution.1.1 preset
    obtain ⟨_,small,_⟩ := QuietOpening.compiled_table run.1 routed collected data hint
    have fits : src.height + WitnessGeneration.demandHeight rows.length < SP1Prime :=
      (Nat.add_le_add short small).trans_lt (by decide : 2^30 + 2^28 < SP1Prime)
    rw [openingLen]
    exact CheckedLedger.of_size_lt size fits balanced

/-- Location of the actual five packet roles and both appended roles in the final
event-counted witness. All 31 readback array identities refer to this same witness. -/
structure Block.Placed (b : Block) (w : EnsembleWitness (withEventCounter ctx)) (original : Source → Table F) : Prop where
  publisher_cells : ∀ id, (w.tables.map Table.table)[position id]? = some (original id).table
  packet_cells : ((w.tables.map Table.table).drop 98).take 5 = b.previous.map Table.table
  opening_cells : ((w.tables.map Table.table).drop 118).take 2 = b.added.map Table.table

private theorem slice_prefix {α : Type*} (xs tail : List α) (start width : ℕ) (inside : start + width ≤ xs.length) :
    ((xs ++ tail).drop start).take width = (xs.drop start).take width := by
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem place
    (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block) (original : Source → Table F)
    (registered : ∀ id, (original id).component = AccessInventory.original id) (cert : b.Certified ctx original registered)
    (sourceCells : ∀ id, (w.tables.map Table.table)[position id]? = some (original id).table) :
    let spatial := install ctx w b.previous b.added cert.previous_roles cert.added_roles
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    b.Placed full original := by
  intro spatial full
  have length : (spatial.tables.map Table.table).length = 120 :=
    (List.length_map ..).trans (spatial.same_length.symm.trans (table_count ctx))
  have placed := install_windows ctx w b.previous b.added cert.previous_roles cert.added_roles
  change ((spatial.tables.map Table.table).drop 98).take 5 = _ ∧ (spatial.tables.map Table.table).drop 118 = _ at placed
  have arrays := ProgramCounterInstallation.compile_arrays (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
  change full.tables.map Table.table = _ at arrays
  constructor
  · intro id
    have small : position id < 98 := (publisherIndex id).isLt
    rw [arrays,List.getElem?_append_left (by omega),install_original _ _ _ _ _ _ _ small,sourceCells]
  · rw [arrays,slice_prefix _ _ _ _ (by omega)]
    exact placed.1
  · rw [arrays,slice_prefix _ _ _ _ (by omega),placed.2]
    exact List.take_of_length_le (by simp [Block.added])

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- The same extended witness preserves every previously registered ledger and pays
the selected table costs at its actual physical heights. -/
structure CumulativeByteReservation (base : EnsembleWitness (withEventCounter ctx)) : Prop where
  /-- Every original interaction is preserved in order, including zero multiplicities. -/
  ledger : ∀ ch ∈ (withEventCounter ctx).channels, (accountReads base).interactionsWith ch = base.interactionsWith ch
  /-- Joint contribution of the RAM and aligned-word tables, including padding. -/
  cost : ((sharedByteSlots ctx (accountReads base)).map (fun i =>
    ((accountReads base).tables[i.val].interactionsWith Channels.byteChannel.toRaw).length)).sum ≤
      444596224 + WriteObservationAssembly.alignedWordByteWidth * 2^28

/-- The selected physical ledgers fit the field on this very resource witness. -/
theorem CumulativeByteReservation.fits {base : EnsembleWitness (withEventCounter ctx)} (reservation : CumulativeByteReservation base) :
    ((sharedByteSlots ctx (accountReads base)).map (fun i =>
      ((accountReads base).tables[i.val].interactionsWith Channels.byteChannel.toRaw).length)).sum < SP1Prime :=
  reservation.cost.trans_lt (by decide)

include execution preset routed collected in
/-- Actual event and packet demands pay the joint reservation on the cumulative extension
of any spatial witness with those generated heights. -/
theorem compiled_shared_byte_reservation (base : EnsembleWitness (withEventCounter ctx))
    (heights : SharedByteHeights base.heights
      (WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events mixed)).card)
      (WitnessGeneration.demandHeight (WriteObservations.wordProbes packets))) : CumulativeByteReservation base := by
  let next := accountReads base
  have retain {i n : ℕ} (old : base.heights[i]? = some n) : next.heights[i]? = some n := by
    rw [show next.heights = _ from CumulativeInstallation.compile_heights ..,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1,old]
  have ram := OrderedGaps.touched_height execution.1.1 preset routed
  obtain ⟨observed,found,_,_,_,_,words,_⟩ := InstalledAssembly.fixedProviderPreset_write_probe_bound ctx execution.1.1 preset
  cases Option.some.inj (collected.symm.trans found)
  have padded : WitnessGeneration.demandHeight (WriteObservations.wordProbes packets) ≤ 2^28 :=
    WitnessGeneration.demandHeight_le_pow (by omega)
  refine ⟨CumulativeInstallation.compile_prior _ _ base _,?_⟩
  change ((sharedByteSlots ctx next).map _).sum ≤ _
  rw [shared_byte_cost ctx next ⟨retain heights.initializer,retain heights.finalizer,retain heights.target,
    retain heights.buffer,retain heights.decoder⟩]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ padded)

/-- The RAM, aligned WRITE words and HINT_READ transfers are paid on the very same
cumulative witness. The eight physical slots include both continuing and final transfers. -/
theorem CumulativeByteReservation.with_hint_reads {base : EnsembleWitness (withEventCounter ctx)}
    (reservation : CumulativeByteReservation base)
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {data : ProverData F}
    (rows : HintReadRows (ctx := ctx) (events := events) (base.tables.map Table.table)
      (run.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)) data) :
    let w := accountReads base
    let ch := (Channels.byteChannel (p := SP1Prime)).toRaw
    ((sharedByteSlots ctx w).map (fun i => (w.tables[i.val].interactionsWith ch).length)).sum +
      ((hintReadTables w).flatMap (·.interactionsWith ch)).length ≤
        496500736 + WriteObservationAssembly.alignedWordByteWidth * 2^28 := by
  have hints := (rows.cumulative.byte_reservation run preset).2
  have both := Nat.add_le_add reservation.cost hints
  exact both.trans_eq (by omega)

/-- The release execution constructs the event-counted witness and its fully constrained
read-budget extension at the canonical header. The physical dispatcher charges the execution's
exact read bytes. Both resource ledgers and the packet ledgers are funded on that construction. -/
theorem compiled :
    let run := release (ctx := ctx) execution preset
    ∃ (mixed : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed),
      ∃ packets, WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets ∧
        let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
        let original := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
        ∃ (w : EnsembleWitness (withEventCounter ctx)) (b : Block), w.publicInput = ctx.header ∧ w.Constraints ∧
          (accountReads w).Constraints ∧ WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads w)) ∧
          observerAndVerifierByteSites (accountReads w) ≤ 403570700 ∧
          originalResidualByteSites ctx (accountReads w) ≤ 71938999 ∧ ReadCharges ctx events w ∧
          b.Placed w original ∧ b.Certified ctx original (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) ∧
          EventLedger ctx events w ∧ (∀ k : Protocol, CheckedLedger (w.interactionsWith k.channel) (b.siteCount k)) ∧
          let src := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
          CheckedLedger (w.interactionsWith src.channel.toRaw) (src.height + b.opening.length) ∧
          CheckedLedger (w.interactionsWith readbackChannel.toRaw) (b.point.length + (records original).length) ∧
          b.FromOpenings ctx events mixed packets data hint ∧ CheckedLedger (w.interactionsWith OrderedMemoryGap.channel.toRaw)
            (gapSites ctx events mixed packets data hint) ∧
          HintReadRows (ctx := ctx) (events := events) (w.tables.map Table.table) run.1 data ∧
          SharedByteHeights w.heights
            (WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events mixed)).card)
            (WitnessGeneration.demandHeight (WriteObservations.wordProbes packets)) ∧ CumulativeByteReservation w := by
  intro run
  obtain ⟨rows,route,packets,collect,front,registered,entries,emitted,_,_,_,alloc,_,_,cap,realized,plan,_,_,_,_,_,_,_,prepared,_⟩ :=
    WriteObservationAssembly.native_observation_allocation (ctx := ctx) execution preset data hint
  refine ⟨rows,route,packets,collect,?_⟩
  intro keys original
  obtain ⟨b,cert,openingOrigin,spanHeight,wordHeight⟩ := generated (ctx := ctx) execution preset route collect data hint
  let native := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  let initial := fundedWitness (ctx := ctx) execution native route data hint packets prepared
  let ordered := OrderedGaps.withSnapshots ctx run.1 route data hint packets initial
  let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
  let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
  have actual := OrderedGaps.source_arrays (ctx := ctx) execution native route data hint packets prepared
  have snapshotChecks := OrderedGaps.withSnapshots_constraints ctx run.1 route data hint packets initial
    (NativeShard.endpoint_lookup_free ctx) (fundedWitness_rows (ctx := ctx) execution native route data hint packets prepared).2
  have spatialChecks := install_constraints ctx ordered b.previous b.added cert.previous_roles cert.added_roles snapshotChecks
    (fun t used => (cert.rows t used).1)
  obtain ⟨eventLedger,checkCounter⟩ := event_ledger execution preset route data hint packets prepared
    b.previous b.added cert.previous_roles cert.added_roles
  have charges : ReadCharges ctx events full := compiled_read_charges (ctx := ctx) execution native data route hint packets prepared
    b cert.previous_roles cert.added_roles emitted cap (observation_dispatch_cells data front registered alloc cap _ _ _)
  have checked : full.Constraints := checkCounter spatialChecks
  have cumulative : (accountReads full).Constraints := CumulativeInstallation.compile_constraints _ (dispatchSlot ctx) full _
    (ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)) checked charges.width charges.within
  have observerCost := (compiled_observer_byte_reservation (ctx := ctx) execution preset route data hint packets
    collect emitted b cert front registered cap alloc _ realized _ _ rfl rfl spanHeight wordHeight prepared).2
  have residualCost := compiled_residual_byte_sites (ctx := ctx) execution preset route data hint packets prepared
    b.previous b.added cert.previous_roles cert.added_roles
  refine ⟨full,b,?_,checked,cumulative,compiled_byte_readers execution native route data hint packets prepared b cert,observerCost,residualCost,charges,place ordered b original _ cert actual,cert,eventLedger,
    whole_packet_ledgers ordered b cert,whole_word_ledger ordered b cert,whole_readback ordered b cert actual,openingOrigin,?_,
    compiled_hint_read_rows (ctx := ctx) execution native route data hint packets prepared b.previous b.added cert.previous_roles cert.added_roles,?_⟩
  · have orderedHeader := OrderedGaps.withSnapshots_publicInput ctx run.1 route data hint packets initial
    have spatialHeader := install_header ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    have fullHeader := ProgramCounterInstallation.compile_publicInput (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    exact fullHeader.trans (spatialHeader.trans (orderedHeader.trans (fundedWitness_rows (ctx := ctx) execution native route data hint packets prepared).1))

  · have paid := source_gap_funded ctx events rows packets data hint run.1 route collect initial b openingOrigin
    have placed := whole_gap ctx ordered b cert
    exact Eq.mpr (congrArg (fun xs => CheckedLedger xs (gapSites ctx events rows packets data hint)) placed) paid
  · suffices heights : SharedByteHeights full.heights
        (WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events rows)).card)
        (WitnessGeneration.demandHeight (WriteObservations.wordProbes packets)) from
      ⟨heights,compiled_shared_byte_reservation execution preset route collect full heights⟩
    apply compiled_byte_heights (ctx := ctx) execution data native route hint packets prepared b cert.previous_roles cert.added_roles wordHeight
    let readers := (HintQueueReaders.freshDemand run.1).readers
    obtain ⟨other,built,_,seen,_⟩ := WriteEffects.Witness.native_inputs run.1 readers
    have sameEntries := Option.some.inj (emitted.symm.trans built)
    have samePackets := Option.some.inj (collect.symm.trans seen)
    rw [← sameEntries] at samePackets
    rw [wordHeight,samePackets]
    exact observation_decoder_height data front registered alloc cap realized _ _ _

end SP1Clean.Export.NativeShard.SpatialReads
