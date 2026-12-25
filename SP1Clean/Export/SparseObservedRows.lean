module

public import SP1Clean.Export.SparseObserverByte
public import SP1Clean.Export.WriteJointObservation
public import SP1Clean.FormalModel.ShardHeader

/-! # Executable original supervisor and all nineteen native observation tables

A single finite retirement pass supplies the Memory version publishers, guest observations,
fresh allocation funding, and closing immutable cursor. The observer's real Byte interactions
enter the original 23-bucket data generator before one canonical ensemble is assembled.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export WriteSourceRegistry
open WriteGeneratedByteClients WriteEffects WriteEffects.Witness WriteAllocation

/-- The 98 original tables with funded providers, and the 19 observers producing part of their demand. -/
structure ObservedRows where
  /-- All original arrays with the complete observer-aware Byte funding. -/
  original : OriginalRows
  /-- The original 19 native observation components in their installed suffix order. -/
  suffix : List (Table SP1Field)
  /-- Chronological sparse inputs retained for the ordered Memory and resource extensions. -/
  retirements : List Retirement
  /-- The actual last allocation state and per-address access frontier. -/
  outgoing : SparseQueue.Cursor × AccessFrontier

/-- The declared target queue token of the observed supervisor. Its outgoing reader and seal
supply the real private head, allocation frontier and timestamp on the observation side. -/
@[expose] def targetToken (target : ExecutionSnapshot) : HostHintQueue.State SP1Field := HostHintQueueBoundary.initial target.host.io.hints

private def observerTables (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (entries : List Entry)
    (packets : List WriteObservations.Packet) (out : SparseQueue.Cursor) (family : Origin → Table SP1Field) (data : ProverData SP1Field) : Option (List (Table SP1Field)) :=
  match sixTables? entries ctx.source.host ctx.target.host with
  | none => none
  | some six => do
    let front ← WriteProbe.Counted.readFront? (fun id => family (.memory id)) (WriteBuffer.packetRows events packets) data
    let effects ← effectTables? ctx.source ctx.target entries data
    let hints ← outgoingTables? ctx.target out data
    let plan ← sliceTable? ctx.source.host ctx.target.host entries data
    return front ++ WriteObservationAssembly.fundedSuffix six data effects hints [plan,closeTable ctx.source ctx.target events data]

/-- Build every observation component around the same funded allocation word table. -/
def observationTables? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (groups : List Retirement)
    (out : SparseQueue.Cursor) (family : Origin → Table SP1Field) (data : ProverData SP1Field) : Option (List (Table SP1Field)) :=
  observerTables ctx events (writeEntries groups (freshReads ctx.source ctx.target groups out).readers)
    (observedPackets groups) out family data

/-- Compile the observer alongside its own original supervisor, using a single sparse pass and
the actual Byte demands of both pieces. -/
@[expose] def observed? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) : Option ObservedRows :=
  let data := ProverData.empty SP1Field
  match retirements? ctx.image ctx.source events with
  | none => none
  | some (groups,out) => do
    let family ← clientFamily? ctx.image ctx.source ctx.target events groups out.1 data (.empty SP1Field)
    let suffix ← observationTables? ctx events groups out.1 family data
    let original ← fundFamily? ctx (targetToken ctx.target) family (observerByteRows suffix) data
    return ⟨original,suffix,groups,out⟩

attribute [local irreducible] base WriteGeneratedByteClients.supervisor
  WriteGeneratedByteClients.tables WriteGeneratedByteClients.demand
  WriteGeneratedByteClients.assemble WriteObservationAssembly.fundedSuffix

/-- The six deterministic observer generators identify the complete physical suffix for any
occurrences returned by the native allocation proof. All use the same sparse retirement cuts. -/
theorem observationTables?_of_cuts {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) {groups : List Retirement} {out : SparseQueue.Cursor × AccessFrontier}
    (ending : AtCut ctx.image ctx.source events events.length out) (len : groups.length = events.length)
    (cuts : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧ Retirement.At ctx.image ctx.source events rows i event r)
    {packets : List WriteObservations.Packet} (samePackets : observedPackets groups = packets)
    {front : List (Table SP1Field)} (builtFront : WriteProbe.Counted.readFront? (WriteMixedSourceTables.compiledSource run routed data hint packets)
      (WriteBuffer.packetRows events packets) data = some front)
    {entries : List Entry} (written : native? ctx.image ctx.source events (HintQueueReaders.freshDemand run.1).readers = some entries)
    {six : SixTables entries ctx.source.host ctx.target.host} (builtSix : sixTables? entries ctx.source.host ctx.target.host = some six)
    (cap : EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host))
    {plan : Table SP1Field} (builtPlan : sliceTable? ctx.source.host ctx.target.host entries data = some plan) :
    let metadata := Metadata.table run.1 (HintQueueReaders.freshDemand run.1).readers written data
    let hints := WriteObservationAssembly.outgoingTables (ctx := ctx) run.1 data
    observationTables? ctx events groups out.1 (reference run routed data hint packets) data = some
      (front ++ WriteObservationAssembly.fundedSuffix six data (WriteObservationAssembly.effectMiddle cap data metadata) hints
        [plan,closeTable ctx.source ctx.target events data]) := by
  intro metadata hints
  let readers := (HintQueueReaders.freshDemand run.1).readers
  have fixed := effectTables?_of_execution run.1 readers written cap data
  have outgoing := outgoingTables?_of_cut run.1 ending data
  have filled : writeEntries groups (freshReads ctx.source ctx.target groups out.1).readers = entries := by
    rw [freshReads_of_cuts run.1 ending len cuts]
    exact Option.some.inj ((writeEntries_of_cuts run.1 len cuts readers).symm.trans written)
  rw [observationTables?,filled,samePackets,observerTables,builtSix]
  dsimp only [Bind.bind]
  change ((WriteProbe.Counted.readFront? (WriteMixedSourceTables.compiledSource run routed data hint packets)
    (WriteBuffer.packetRows events packets) data).bind _) = _
  rw [builtFront,Option.bind_some,fixed,Option.bind_some,outgoing,Option.bind_some,builtPlan]
  rfl

/-- The physical registration, canonical cells and signed observation receipts for the emitted rows. -/
@[expose] def ObservedRows.Correct {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (made : ObservedRows) : Prop :=
    let bounds := InstalledAssembly.nativeBounds preset
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events := execution.1.mono bounds
    let finish := targetToken ctx.target
    let data := ProverData.empty SP1Field
    let hint := ProverHint.empty SP1Field
    retirements? ctx.image ctx.source events = some (made.retirements,made.outgoing) ∧
    made.original.tables.map Table.component = (base ctx.image ctx.source ctx.target finish).tables ∧
      ∃ (rows : List MixedCompiledRow)
        (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
        (packets : List WriteObservations.Packet), WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets ∧
        made.retirements.flatMap Retirement.memory = MixedMemoryHistory.stream ctx.image ctx.source events rows ∧
        observedPackets made.retirements = packets ∧
        ∃ (entries : List Entry), native? ctx.image ctx.source events (HintQueueReaders.freshDemand run.1).readers = some entries ∧
        ∃ prepared : WriteObservationAssembly.ObserverRows ctx.source ctx.target ctx.limits entries made.suffix,
          let reads := WriteGeneratedByteClients.demand run routed finish data hint ctx.header packets made.suffix
          let bank := WriteByteProviderInstallation.ofReaders ctx.image ctx.source ctx.target finish data reads
            (fun i seen => (WriteGeneratedByteClients.reads run routed finish data hint ctx.header packets
              (((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1) made.suffix prepared.byteReads i seen).2)
          made.original.tables.map Table.table = (supervisor run routed finish data hint ctx.header packets bank).tables.map Table.table ∧
          ∀ remaining, WriteObservationAssembly.ObservationInstallation (ctx := ctx) run routed data hint finish ctx.header packets entries
            made.suffix prepared.registered remaining

/-- Every admitted fixed-preset statement computes all nineteen supplied observer tables
and the 98 original tables they fund. All row identities and signed protocols certified by
the original observation allocation belong to the same physical output. -/
theorem observed?_of_statement {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ made, observed? ctx events = some made ∧ made.Correct execution preset := by
  let bounds := InstalledAssembly.nativeBounds preset
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events := execution.1.mono bounds
  let finish := targetToken ctx.target
  let data := ProverData.empty SP1Field
  let hint := ProverHint.empty SP1Field
  obtain ⟨rows,routed,packets,received,front,builtFront,frontReg,entries,written,_,_,_,six,checkedSix,_,cap,_,plan,builtPlan,_,_,_,_,_,_,_,prepared,installation⟩ :=
    WriteObservationAssembly.native_observation_allocation (ctx := ctx) execution preset data hint
  obtain ⟨otherRows,otherRoute,otherCount⟩ := admissibleExecution_routeMixedRows run.1
  have count : rows.length = events.length := (Option.some.inj (otherRoute.symm.trans routed)) ▸ otherCount
  obtain ⟨groups,out,pass,ending,len,cuts⟩ := retirements?_of_admissible run.1 routed
  let family := reference run routed data hint packets
  let readers := (HintQueueReaders.freshDemand run.1).readers
  have entryEq : writeEntries groups readers = entries :=
    Option.some.inj ((writeEntries_of_cuts run.1 len cuts readers).symm.trans written)
  obtain ⟨other,equal,_,seen,_⟩ := native_inputs run.1 readers
  rw [Option.some.inj (equal.symm.trans written)] at seen
  have samePackets : observedPackets groups = packets := by
    rw [← writeEntries_packets groups readers,entryEq]
    exact Option.some.inj (seen.symm.trans received)
  have families := clientFamily?_of_cuts run routed data hint ending len count cuts
  rw [samePackets] at families
  let metadata := Metadata.table run.1 readers written data
  let hints := WriteObservationAssembly.outgoingTables (ctx := ctx) run.1 data
  let suffix := front ++ WriteObservationAssembly.fundedSuffix six data (WriteObservationAssembly.effectMiddle cap data metadata) hints
    [plan,closeTable ctx.source ctx.target events data]
  have components : observationTables? ctx events groups out.1 family data = some suffix :=
    observationTables?_of_cuts run routed data hint ending len cuts samePackets builtFront written checkedSix.toChecked.computed cap builtPlan
  let clients := WriteGeneratedByteClients.tables run routed finish data hint ctx.header packets
  let input := WriteGeneratedByteClients.demand run routed finish data hint ctx.header packets suffix
  have limbs : ctx.header.LimbBounds := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  let typed := WriteGeneratedByteClients.reads run routed finish data hint ctx.header packets limbs suffix prepared.byteReads
  let serve := fun i (used : i ∈ input) => (typed i used).2
  let paid := fun i => ByteProviderDemand.table (ByteProviderDemand.requested input) (ByteProviderDemand.readerCount input)
    (ByteProviderDemand.requested_servable input serve) data (WriteByteProviderInstallation.provider i)
  let made : ObservedRows := ⟨⟨finish,assemble clients paid⟩,suffix,groups,out⟩
  refine ⟨made,?_,pass,assembled_layout run routed finish data hint ctx.header packets input serve,rows,routed,packets,received,
    (physical_histories len count cuts).2.2,samePackets,entries,written,prepared,assembled_arrays run routed finish data hint ctx.header packets input serve,installation⟩
  have funding := fundFamily?_observer run routed finish data hint packets prepared.registered limbs prepared.byteReads
  rw [observed?,pass]
  dsimp only [Bind.bind]
  rw [families,Option.bind_some,components,Option.bind_some,funding]
  rfl

end SP1Clean.TraceGen.SparseTape
