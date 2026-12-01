import SP1Clean.Export.SparseOrderedSnapshots
import SP1Clean.Export.SparseSpatialReadBlock
import SP1Clean.Export.SpatialCommitmentLedger
import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Export.SpatialSyscallFunding
import SP1Clean.Export.MixedCpuStateLedger
import SP1Clean.Export.SpatialPublicValuesFunding
import SP1Clean.Export.SpatialPermissionMembership
import SP1Clean.Export.SpatialOrdinaryObservationFunding
import SP1Clean.Export.SpatialWriteCursorFunding
import SP1Clean.Export.SpatialWritePositionFunding
import SP1Clean.Export.SpatialFinalMemoryLedgers
import SP1Clean.Export.SpatialSnapshotMembership
import SP1Clean.Export.SpatialMemoryFunding
import SP1Clean.Export.SpatialMemoryOrder
import SP1Clean.Export.SpatialHostRamFunding
import SP1Clean.Export.SpatialHostCallFunding
import SP1Clean.Export.SpatialExitFunding
import SP1Clean.Export.SpatialWriteEffectLedgers
import SP1Clean.Export.SpatialProgramFunding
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
    let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let ends := terminals ctx.source.sail.memorySnapshot stream keys data hint
    ∃ b : Block, (splitBlock? ctx stream ends batch original data).map Subtype.val = some b ∧
      b.Certified ctx original (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) ∧
      b.FromOpenings ctx events mixed packets data hint ∧ b.FromBuffer events packets data ∧ b.FromPackets events packets data ∧
      b.spans.length = WitnessGeneration.demandHeight packets.length ∧
      b.words.length = WitnessGeneration.demandHeight (WriteObservations.wordProbes packets) := by
  intro run batch keys original stream ts
  let touched := QuietWordIntervals.touchedCells stream
  let opens := QuietOpening.packetOpenings ctx.source.sail.memory touched (ts.map Terminal.key).toArray batch
  let physical := Counted.live (records original)
  obtain ⟨m,route,pkts,collect,built⟩ := WriteMixedSourceTables.split_packet_tables run data hint
  have sameMixed := Option.some.inj (route.symm.trans routed)
  subst m
  have samePackets := Option.some.inj (collect.symm.trans collected)
  subst pkts
  obtain ⟨requests,requested,hs,ho,hq,hp,hspan,hw,checked,readback,versions,emitted,reads,headers,buffer⟩ := built
  let rows := opens.map QuietOpening.PacketOpening.supply
  let opening := QuietOpening.table ctx.source.sail.memory rows data ho
  let src := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
  obtain ⟨ids,selected,fixedC,fixedG,size,balanced⟩ := QuietOpening.inputs_source_funded ctx.source.sail.memory touched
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
  have scheduled : (splitBlock? ctx stream ts batch original data).map Subtype.val = some b :=
    splitBlock?_of_route ctx stream ts batch original data requested hs ho hq hp hspan hw selected
  refine ⟨b,scheduled,⟨rfl,rfl,checked_rows b checked ⟨fixedC,fixedG⟩,?_,?_,?_,?_,?_,?_⟩,
    ⟨ho,rfl⟩,⟨hspan,hw,rfl,rfl⟩,⟨hp,rfl⟩,spanLen,wordLen⟩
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

/-- The physical allocator cells come from every chronological WRITE, with the immutable
reader counts chosen from the same admitted run. This provenance survives later changes to
the verifier, provider bank and queue seal. -/
def AllocatorOrigin (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (data : ProverData F) (cells : Option (List (Array F))) : Prop :=
  ∃ entries, WriteEffects.Witness.native? ctx.image ctx.source events (HintQueueReaders.freshDemand run).readers = some entries ∧
    ∃ fit, cells = some (WriteAllocation.stepTable (WriteEffects.Witness.inputs entries).nodes data fit).table

/-- Facts about one generated spatial witness. The packed rows, resource counters and
all physical ledgers refer to the same execution and row arrays. -/
structure CompiledRows (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (mixed : List MixedCompiledRow) (packets : List WriteObservations.Packet) (data : ProverData F) (hint : ProverHint F)
    (original : Source → Table F) (registered : ∀ id, (original id).component = AccessInventory.original id)
    (base : EnsembleWitness (withEventCounter ctx)) (b : Block) : Prop where
  /-- The data-only temporal and quiet routing selects precisely the certified block. -/
  scheduledBlock :
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let keys := registerRequests (!batch.isEmpty)
    let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let ends := terminals ctx.source.sail.memorySnapshot stream keys data hint
    (splitBlock? ctx stream ends batch original data).map Subtype.val = some b
  /-- The verifier sees the canonical public input. -/
  header : base.publicInput = ctx.header
  /-- Constraints hold before cumulative read accounting. -/
  baseConstraints : base.Constraints
  /-- All cumulative witness rows satisfy their constraints at final data. -/
  constraints : (accountReads base).Constraints
  /-- All physical Byte requests have the expected direction and servable payload. -/
  byteReaders : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads base))
  /-- The public verifier and observer suffix pay for their padding. -/
  observerCost : observerAndVerifierByteSites (accountReads base) ≤ 403570700
  /-- The original supervisor clients fit their execution-derived budget. -/
  residualCost : originalResidualByteSites ctx (accountReads base) ≤ 71938999
  /-- Every physical Program fetch balances against the ROM, including checkpoint padding. -/
  program : ((accountReads base).interactionsWith Channels.programChannel.toRaw).length ≤ 541065217 ∧
    LogUpBalanced ((accountReads base).interactionsWith Channels.programChannel.toRaw)
  /-- Public and deferred COMMIT lanes read the immutable statement declarations. -/
  declarations : let ledger := (accountReads base).interactionsWith (CommitmentDeclaration.channel (p := SP1Prime)).toRaw
    (Balance.logUp (F := F)).fits ledger.length ∧ LogUpBalanced ledger
  /-- The public exit code is balanced against the padded ECALL and checkpoint ledgers. -/
  exitCode : let ledger := (accountReads base).interactionsWith (Channels.exitChannel (p := SP1Prime)).toRaw
    (Balance.logUp (F := F)).fits ledger.length ∧ LogUpBalanced ledger
  /-- All physical ordinary producers and the chronological consumer use the same successors. -/
  ordinaryObservation : CheckedLedger ((accountReads base).interactionsWith InstructionReceipt.channel.toRaw)
      (WriteOrdinaryReceipts.sites (mixed.filterMap MixedCompiledRow.ordinaryObservation?)) ∧
    CheckedLedger ((accountReads base).interactionsWith SP1Clean.OrdinaryObservation.stateChannel.toRaw)
      (2 * WitnessGeneration.demandHeight (events.countP ExecutionEvent.isOrdinary) + 4)
  /-- The actual ECALL cells pay all eight host calls, charging every padded receiver row. -/
  hostCall : CheckedLedger ((accountReads base).interactionsWith HostCallChip.channel.toRaw) (hostCallSites (ctx := ctx) run.1 data packets)
  /-- Generic syscall routing counts one disabled occurrence per scheduled ECALL row. -/
  syscall : CheckedLedger ((accountReads base).interactionsWith Channels.syscallChannel.toRaw) (syscallSites mixed)
  /-- Historical ECALL commitment reads agree with the two physical banks at their complete padded heights. -/
  publicValues : CheckedLedger ((accountReads base).interactionsWith Channels.publicValuesChannel.toRaw)
    (WriteMixedHostTables.historicalSites run mixed)
  /-- Padded HINT_READ transfers each fund a request and its matching update. -/
  hostRam : CheckedLedger ((accountReads base).interactionsWith HostRamAccessChip.channel.toRaw) (WriteHostRamLedger.sites events)
  /-- Every dispatched byte interval is paid by its actual grouped guest-word slices. -/
  writePositions : CheckedLedger ((accountReads base).interactionsWith WriteEffects.positionChannel.toRaw)
    (writePositionSites events packets)
  /-- All padded dispatcher transitions and the two endpoints of the chronological WRITE cursor. -/
  writeCursor : CheckedLedger ((accountReads base).interactionsWith WriteEffects.cursorChannel.toRaw)
    (2 + 2 * WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall))
  /-- The two final-value receipts and the verifier’s exact tagged changes consume the terminal rows. -/
  finalMemory : ∀ k : FinalMemoryLedgers.Kind, CheckedLedger (base.interactionsWith k.channel)
    (FinalMemoryLedgers.sites ctx events mixed packets data hint k)
  /-- Register and RAM readers meet their counted physical bank at both complete endpoints. -/
  membership : ∀ closing ram, CheckedLedger (base.interactionsWith (SnapshotMembership.channel ctx closing ram))
    (SnapshotMembership.sites ctx closing ram events mixed packets data hint)
  /-- Every physical transfer, both boundaries and checkpoint padding on the common Memory bus. -/
  memory : let ledger := base.interactionsWith Channels.memoryChannel.toRaw
    ledger.length ≤ 1_958_740_038 ∧ LogUpBalanced ledger
  /-- Both complete ordered Memory walks use these exact padded register and RAM heights. -/
  memoryOrder : ∀ k : MemoryOrder, CheckedLedger (base.interactionsWith k.channel) (MemoryOrder.sites ctx events mixed packets data hint)
  /-- All spatial CPU State edges pay the verifier's two public endpoints. -/
  cpuState : let ledger := (accountReads base).interactionsWith Channels.stateChannel.toRaw
    (Balance.logUp (F := F)).fits ledger.length ∧ LogUpBalanced ledger
  /-- The fixed interval table serves all padded guard rows on the final Byte-funded witness. -/
  permissionMembership : ∀ typed, CheckedLedger
    ((ByteFunding.replace ctx (accountReads base) typed).interactionsWith ctx.image.writePermissionTable.channel.toRaw)
    (SpatialPermissionMembership.sites ctx.image events mixed)
  /-- Both WRITE buffer senders pay their retained host-effect receivers. -/
  bufferEffects : ∀ k : BufferEffect, CheckedLedger ((accountReads base).interactionsWith k.channel) (k.sites packets)
  /-- Each retained protocol keeps the complete balance and capacity of the original observer. -/
  retained : ∀ k : RetainedProtocol, let ledger := (accountReads base).interactionsWith k.channel
    (Balance.logUp (F := F)).fits ledger.length ∧ LogUpBalanced ledger
  /-- The dispatcher charges the execution's real read total. -/
  charges : ReadCharges ctx events base
  /-- Each observer role occupies its installed slot. -/
  placement : b.Placed base original
  /-- The spatial WRITE block checks the original publisher records. -/
  certified : b.Certified ctx original registered
  /-- The retired event rows fund the public event count. -/
  retired : EventLedger ctx events base
  /-- Header, buffer, read and version messages are funded at their physical counts. -/
  packet : ∀ k : Protocol, CheckedLedger (base.interactionsWith k.channel) (b.siteCount k)
  /-- The verifier-fixed memory word table funds the quiet openings. -/
  fixedWords : let src := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
    CheckedLedger (base.interactionsWith src.channel.toRaw) (src.height + b.opening.length)
  /-- The point table consumes the original publishers' readback messages. -/
  readback : CheckedLedger (base.interactionsWith readbackChannel.toRaw) (b.point.length + (records original).length)
  /-- The actual opening rows are built from the execution's touched cells. -/
  openings : b.FromOpenings ctx events mixed packets data hint
  /-- The complete ordered-gap channel accounts for the physical opening sites. -/
  gaps : CheckedLedger (base.interactionsWith OrderedMemoryGap.channel.toRaw) (gapSites ctx events mixed packets data hint)
  /-- The original hint-transfer rows survive spatial installation. -/
  hintRows : HintReadRows (ctx := ctx) (events := events) (base.tables.map Table.table) run.1 data
  /-- The retained outgoing queue seal commits the private state generated by this execution. -/
  outgoingSeal : (base.tables.map Table.table)[109]? = some (HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints
    (WriteObservationAssembly.outgoingState (ctx := ctx) run.1) data).table
  /-- All fresh-node tickets use the literal original guarded allocator cells. -/
  allocatorOrigin : AllocatorOrigin run.1 data ((base.tables.map Table.table)[114]?)
  /-- The RAM and aligned-word slots have their compiled heights. -/
  heights : SharedByteHeights base.heights
    (WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events mixed)).card)
    (WitnessGeneration.demandHeight (WriteObservations.wordProbes packets))
  /-- Cumulative funding preserves the base ledgers and their shared reservation. -/
  capacity : CumulativeByteReservation base

/-- Populate the 121-table event-counted spatial ensemble from the retained sparse tape,
using the original publisher rows exactly as they occur on its incoming ordered witness. -/
def countedWitness? : Option (EnsembleWitness (withEventCounter ctx)) :=
  let raw := SparseTape.observedRows execution preset
  let batch := WriteBuffer.packetRows (p := SP1Prime) events (SparseTape.observedPackets raw.retirements)
  countedBlock? ctx (SparseTape.orderedWitness execution preset) (raw.retirements.flatMap SparseTape.Retirement.memory)
    (SparseTape.orderedInputs execution preset).ends batch (.empty F)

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
        ∃ (w : EnsembleWitness (withEventCounter ctx)) (b : Block),
          (data = .empty F → hint = .empty F → countedWitness? (ctx := ctx) execution preset = some w) ∧
          CompiledRows run mixed packets data hint original
          (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) w b := by
  intro run
  obtain ⟨rows,route,packets,collect,front,madeFront,registered,entries,emitted,_,_,_,alloc,paid,_,cap,realized,plan,madePlan,_,_,_,_,_,_,_,prepared,remaining⟩ :=
    WriteObservationAssembly.native_observation_allocation (ctx := ctx) execution preset data hint
  refine ⟨rows,route,packets,collect,?_⟩
  intro keys original
  obtain ⟨b,scheduled,cert,openingOrigin,bufferOrigin,packetOrigin,spanHeight,wordHeight⟩ := generated (ctx := ctx) execution preset route collect data hint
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
  have heights : SharedByteHeights full.heights
      (WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events rows)).card)
      (WitnessGeneration.demandHeight (WriteObservations.wordProbes packets)) := by
    apply compiled_byte_heights (ctx := ctx) execution data native route hint packets prepared b cert.previous_roles cert.added_roles wordHeight
    let readers := (HintQueueReaders.freshDemand run.1).readers
    obtain ⟨other,built,_,seen,_⟩ := WriteEffects.Witness.native_inputs run.1 readers
    have sameEntries := Option.some.inj (emitted.symm.trans built)
    have samePackets := Option.some.inj (collect.symm.trans seen)
    rw [← sameEntries] at samePackets
    rw [wordHeight,samePackets]
    exact observation_decoder_height data front registered alloc cap realized _ _ _

  have sealCells : (full.tables.map Table.table)[109]? = some (HostHintSnapshot.Seal.tableFor ctx.target.host.io.hints
      (WriteObservationAssembly.outgoingState (ctx := ctx) run.1) data).table := by
    have placed := installed_observer_cells ordered b cert.previous_roles cert.added_roles 109 (by decide) (by decide)
    have kept := OrderedGaps.retained_arrays ctx run.1 route data hint packets initial 109 (by decide) (by decide)
    refine placed.trans (kept.trans ?_)
    unfold initial fundedWitness
    apply assembled_suffix_cells (ctx := ctx) (i := 11) execution data
    have length : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,length]; decide),List.length_map,length]
    rfl
  have nodeCells : AllocatorOrigin run.1 data ((full.tables.map Table.table)[114]?) := by
    refine ⟨entries,emitted,alloc.nodeFit,?_⟩
    have placed := installed_observer_cells ordered b cert.previous_roles cert.added_roles 114 (by decide) (by decide)
    have kept := OrderedGaps.retained_arrays ctx run.1 route data hint packets initial 114 (by decide) (by decide)
    refine placed.trans (kept.trans ?_)
    unfold initial fundedWitness
    apply assembled_suffix_cells (ctx := ctx) (i := 16) execution data
    have length : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
    rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,length]; decide),List.length_map,length]
    rfl
  have declarations := (compiled_declarations (ctx := ctx) execution native route data hint packets prepared b cert).1
  have exitCode := (compiled_exit (ctx := ctx) execution preset route data hint packets prepared b.previous b.added
    cert.previous_roles cert.added_roles).1
  have computed : data = .empty F → hint = .empty F → countedWitness? (ctx := ctx) execution preset = some full := by
    rintro rfl rfl
    have suffix := SparseTape.observedRows_suffix execution preset route collect madeFront emitted paid.toChecked.computed cap madePlan
    have prior := SparseTape.nativeWitness_eq_funded execution preset route collect emitted suffix prepared
    have orderedEq := SparseTape.orderedWitness_eq execution preset route collect
    rw [prior] at orderedEq
    obtain ⟨memory,packetsEq⟩ := SparseTape.observedRows_history execution preset route collect
    rw [countedWitness?,memory,packetsEq,SparseTape.orderedInputs_ends execution preset route collect,orderedEq]
    exact countedBlock?_of_split ctx ordered _ _ _ original _ actual scheduled cert.previous_roles cert.added_roles
  refine ⟨full,b,computed,{
    scheduledBlock := scheduled
    header := ?_
    outgoingSeal := sealCells
    allocatorOrigin := nodeCells
    baseConstraints := checked
    constraints := cumulative
    byteReaders := compiled_byte_readers execution native route data hint packets prepared b cert
    observerCost := observerCost
    residualCost := residualCost
    program := compiled_program (ctx := ctx) execution preset route data hint packets prepared b.previous b.added
      cert.previous_roles cert.added_roles
    declarations := ⟨declarations.fits,declarations.signed⟩
    exitCode := ⟨exitCode.fits,exitCode.signed⟩
    hostCall := (compiled_host_call (ctx := ctx) execution native route data hint packets collect prepared b cert packetOrigin).1
    syscall := compiled_syscall (ctx := ctx) execution preset route data hint packets prepared b.previous b.added cert.previous_roles cert.added_roles
    publicValues := compiled_publicValues (ctx := ctx) execution native route data hint packets prepared b.previous b.added
      cert.previous_roles cert.added_roles
    hostRam := compiled_hostRam (ctx := ctx) execution native route data hint packets prepared b.previous b.added
      cert.previous_roles cert.added_roles
    ordinaryObservation := compiled_ordinaryObservation (ctx := ctx) execution native route data hint packets prepared
      b.previous b.added cert.previous_roles cert.added_roles
    writePositions := by
      apply compiled_writePositions (ctx := ctx) execution native route data hint packets prepared emitted collect cap.dispatches alloc.groupFit _ _
        b.previous b.added cert.previous_roles cert.added_roles
      all_goals
        have first : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
        rw [List.getElem?_append_right (by rw [first]; decide),first]
        rfl
    writeCursor := by
      apply compiled_writeCursor (ctx := ctx) execution native route data hint packets prepared emitted cap.dispatches _ _
        b.previous b.added cert.previous_roles cert.added_roles
      all_goals
        have first : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
        rw [List.getElem?_append_right (by rw [first]; decide),first]
        rfl
    finalMemory := FinalMemoryLedgers.compiled ctx run.1 route data hint packets initial b.previous b.added cert.previous_roles cert.added_roles
    membership := SnapshotMembership.compiled execution.1.1 preset route data hint packets initial b.previous b.added
      cert.previous_roles cert.added_roles
    memory := by
      have paid := MemoryFunding.compiled (ctx := ctx) execution native route data hint packets prepared
        b.previous b.added cert.previous_roles cert.added_roles
      exact ⟨paid.size.le.trans (MixedPhysicalMemory.capacity run route _ data hint),paid.signed⟩
    memoryOrder := MemoryOrder.compiled ctx run.1 route data hint packets initial b.previous b.added cert.previous_roles cert.added_roles
    cpuState := by
      have paid := (compiled_cpu_state (ctx := ctx) execution native route data hint packets prepared preset
        b.previous b.added cert.previous_roles cert.added_roles).1
      exact ⟨paid.fits,paid.signed⟩
    permissionMembership := (compiled_permission_membership (ctx := ctx) execution preset route data hint packets prepared
      b.previous b.added cert.previous_roles cert.added_roles).2
    bufferEffects := fun k => (compiled_buffer_effects (ctx := ctx) execution route data hint packets preset collect emitted
      b cert bufferOrigin front registered cap alloc _ realized _ _ prepared k).1
    retained := fun k => by
      have result := (compiled_observer_funding (ctx := ctx) route data hint packets execution native prepared
        remaining b.previous b.added cert.previous_roles cert.added_roles k).1
      exact ⟨result.fits,result.signed⟩
    charges := charges
    placement := place ordered b original _ cert actual
    certified := cert
    retired := eventLedger
    packet := whole_packet_ledgers ordered b cert
    fixedWords := whole_word_ledger ordered b cert
    readback := whole_readback ordered b cert actual
    openings := openingOrigin
    gaps := ?_
    hintRows := compiled_hint_read_rows (ctx := ctx) execution native route data hint packets prepared b.previous b.added cert.previous_roles cert.added_roles
    heights := heights
    capacity := compiled_shared_byte_reservation execution preset route collect full heights }⟩
  · have orderedHeader := OrderedGaps.withSnapshots_publicInput ctx run.1 route data hint packets initial
    have spatialHeader := install_header ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    have fullHeader := ProgramCounterInstallation.compile_publicInput (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    exact fullHeader.trans (spatialHeader.trans (orderedHeader.trans (fundedWitness_rows (ctx := ctx) execution native route data hint packets prepared).1))

  · have paid := source_gap_funded ctx events rows packets data hint run.1 route collect initial b openingOrigin
    have placed := whole_gap ctx ordered b cert
    exact Eq.mpr (congrArg (fun xs => CheckedLedger xs (gapSites ctx events rows packets data hint)) placed) paid

end SP1Clean.Export.NativeShard.SpatialReads
