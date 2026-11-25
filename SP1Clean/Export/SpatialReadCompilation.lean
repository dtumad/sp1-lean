import SP1Clean.Export.SpatialReadInstallation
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

/-- The five original packet consumers and suppliers, the quiet opening and its fixed source. -/
structure Block where
  point : Table F
  probe : Table F
  packet : Table F
  spans : Table F
  words : Table F
  opening : Table F
  fixed : Table F

/-- The native order of the five existing observer roles. -/
def Block.previous (b : Block) := [b.point,b.probe,b.packet,b.spans,b.words]

/-- The two additional roles after the ordered native shard. -/
def Block.added (b : Block) := [b.opening,b.fixed]

private abbrev paid (xs : List (Interaction F)) := CheckedLedger xs xs.length

private theorem paid_of {xs : List (Interaction F)} {n : ℕ} (h : CheckedLedger xs n) : paid xs :=
  ⟨rfl,h.signed,h.fits,h.matched⟩

/-- Local proof obligations of the actual seven generated tables, including all publisher
occurrences on the original temporal channel and the aligned-word snapshot source. -/
structure Block.Certified (b : Block) (ctx : InstalledAssembly.Context) (original : Source → Table F)
    (registered : ∀ id, (original id).component = AccessInventory.original id) : Prop where
  previous_roles : b.previous.map Table.component = packetComponents
  added_roles : b.added.map Table.component = extra ctx
  rows : ∀ t ∈ b.previous ++ b.added, t.Constraints ∧ t.Guarantees
  readback : paid (AccessInventory.ledger original registered b.point)
  versions : paid (b.point.interactionsWith versionChannel.toRaw ++ b.opening.interactionsWith versionChannel.toRaw ++
    b.probe.interactionsWith versionChannel.toRaw)
  reads : paid (b.probe.interactionsWith readChannel.toRaw ++ b.packet.interactionsWith readChannel.toRaw ++ b.words.interactionsWith readChannel.toRaw)
  headers : paid (b.packet.interactionsWith WritePacket.channel.toRaw ++ b.spans.interactionsWith WritePacket.channel.toRaw)
  buffer : paid (b.spans.interactionsWith WriteBuffer.channel.toRaw ++ b.words.interactionsWith WriteBuffer.channel.toRaw)
  fixedWords : let ch := (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).channel.toRaw
    paid (b.fixed.interactionsWith ch ++ b.opening.interactionsWith ch)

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
    ∃ b : Block, b.Certified ctx original (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) := by
  intro run batch keys original
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let touched := QuietWordIntervals.touchedCells stream
  let ts := terminals ctx.source.sail.memorySnapshot stream keys data hint
  let opens := QuietOpening.packetOpenings ctx.source.sail.memory touched (ts.map Terminal.key).toArray batch
  let physical := Counted.live (records original)
  obtain ⟨m,route,pkts,collect,built⟩ := WriteMixedSourceTables.split_packet_tables run data hint
  obtain rfl := Option.some.inj (route.symm.trans routed)
  obtain rfl := Option.some.inj (collect.symm.trans collected)
  obtain ⟨requests,_,hs,ho,hq,hp,hspan,hw,checked,readback,versions,_,reads,headers,buffer⟩ := built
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
  refine ⟨b,⟨rfl,rfl,?_,paid_of readback,paid_of versions,paid_of reads,paid_of headers,paid_of buffer,?_⟩⟩
  · exact checked_rows b checked ⟨fixedC,fixedG⟩
  · have short := WriteQuietCapacity.source_height execution.1.1 preset
    obtain ⟨_,small,_⟩ := QuietOpening.compiled_table run.1 routed collected data hint
    have fits : src.height + WitnessGeneration.demandHeight rows.length < SP1Prime :=
      (Nat.add_le_add short small).trans_lt (by decide : 2^30 + 2^28 < SP1Prime)
    exact paid_of (CheckedLedger.of_size_lt size fits balanced)

/-- Location of the actual five packet roles and both appended roles in the final
event-counted witness. All 31 readback array identities refer to this same witness. -/
structure Block.Placed (b : Block) (w : EnsembleWitness (withEventCounter ctx)) (original : Source → Table F) : Prop where
  publisher_cells : ∀ id, (w.tables.map Table.table)[position id]? = some (original id).table
  packet_cells : ((w.tables.map Table.table).drop 98).take 5 = b.previous.map Table.table
  opening_cells : ((w.tables.map Table.table).drop 118).take 2 = b.added.map Table.table

private theorem position_lt (id : Source) : position id < 98 := by
  cases id with
  | ordinary chip => cases chip <;> decide
  | host family => cases family with
    | ecall => decide
    | word last => cases last <;> decide
  | refresh => decide
  | finalizer ram => cases ram <;> decide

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
    have small := position_lt id
    rw [arrays,List.getElem?_append_left (by omega),install_original _ _ _ _ _ _ _ small,sourceCells]
  · rw [arrays,slice_prefix _ _ _ _ (by omega)]
    exact placed.1
  · rw [arrays,slice_prefix _ _ _ _ (by omega),placed.2]
    exact List.take_of_length_le (by simp [Block.added])

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- A release statement execution alone constructs the physical point/quiet packet block
on a single 121-table event-counted witness at the canonical public header. Its two
funding sources and all five read protocols satisfy their complete local ledgers. -/
theorem compiled :
    let run := release (ctx := ctx) execution preset
    ∃ (mixed : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed),
      ∃ packets, WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets ∧
        let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
        let original := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
        ∃ (w : EnsembleWitness (withEventCounter ctx)) (b : Block), w.publicInput = ctx.header ∧
          b.Placed w original ∧ b.Certified ctx original (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys) := by
  intro run
  obtain ⟨rows,route,packets,collect,front,_,entries,_,_,_,_,alloc,_,_,cap,_,plan,_,_,_,_,_,_,_,prepared,_⟩ :=
    WriteObservationAssembly.native_observation_allocation (ctx := ctx) execution preset data hint
  refine ⟨rows,route,packets,collect,?_⟩
  intro keys original
  obtain ⟨b,cert⟩ := generated (ctx := ctx) execution preset route collect data hint
  let native := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  let initial := fundedWitness (ctx := ctx) execution native route data hint packets prepared
  let ordered := OrderedGaps.withSnapshots ctx run.1 route data hint packets initial
  let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
  let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
  refine ⟨full,b,?_,?_,cert⟩
  · have orderedHeader := OrderedGaps.withSnapshots_publicInput ctx run.1 route data hint packets initial
    have spatialHeader := install_header ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    have fullHeader := ProgramCounterInstallation.compile_publicInput (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    exact fullHeader.trans (spatialHeader.trans (orderedHeader.trans (fundedWitness_rows (ctx := ctx) execution native route data hint packets prepared).1))
  · exact place ordered b original _ cert (OrderedGaps.source_arrays (ctx := ctx) execution native route data hint packets prepared)

end SP1Clean.Export.NativeShard.SpatialReads
