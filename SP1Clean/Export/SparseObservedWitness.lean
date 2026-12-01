import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Export.SparseObservedRows

/-! # Constructing the public native shard witness from its chronological tape

The original 98 components and nineteen observation components are generated jointly
before canonicalizing the rows. The statement then appends the verifier-owned commitment
provider and installs the public endpoint checks. The observed row and declaration
receipts apply to the computed witness at its own public header and heights.
-/

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export
open WriteSourceRegistry WriteObservationAssembly WriteGeneratedByteClients

private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
private abbrev decl := (CommitmentDeclaration.channel (p := SP1Prime)).toRaw

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

include execution preset in
private theorem success : (observed? ctx events).isSome := by
  obtain ⟨made,built,_⟩ := observed?_of_statement execution preset
  exact Option.isSome_iff_exists.mpr ⟨made,built⟩

/-- Read both sets of generated arrays. The semantic proof and resource bounds erase. -/
def observedRows : ObservedRows := (observed? ctx events).get (success execution preset)

/-- All physical observations and their installed protocols belong to the computed rows. -/
theorem observedRows_correct : (observedRows execution preset).Correct execution preset := by
  obtain ⟨made,built,ok⟩ := observed?_of_statement execution preset
  have eqn : made = observedRows execution preset := Option.some.inj (built.symm.trans (Option.some_get _).symm)
  exact eqn ▸ ok

/-- The emitted retirements and closing cursor are exactly the successful sparse traversal. -/
theorem observedRows_retirements :
    let raw := observedRows execution preset
    retirements? ctx.image ctx.source events = some (raw.retirements,raw.outgoing) :=
  (observedRows_correct execution preset).1

/-- The subsequent spatial compiler gets exactly the chronological RAM stream and WRITE
packets without performing a second retirement pass. -/
theorem observedRows_history {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    {packets : List WriteObservations.Packet}
    (received : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets) :
    let groups := (observedRows execution preset).retirements
    groups.flatMap Retirement.memory = MixedMemoryHistory.stream ctx.image ctx.source events rows ∧ observedPackets groups = packets := by
  obtain ⟨_,_,rs,found,ps,seen,memory,batch,_⟩ := observedRows_correct execution preset
  cases Option.some.inj (found.symm.trans routed)
  cases Option.some.inj (seen.symm.trans received)
  exact ⟨memory,batch⟩

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native),execution.1.2⟩

/-- Every set of genuine native allocation outputs, including one chosen inside another
existential construction, gives exactly the public compiler's physical suffix. -/
theorem observedRows_suffix {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    {packets : List WriteObservations.Packet}
    (received : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    {front : List (Table F)} (builtFront : WriteProbe.Counted.readFront?
      (WriteMixedSourceTables.compiledSource (release execution preset) routed (.empty F) (.empty F) packets)
      (WriteBuffer.packetRows events packets) (.empty F) = some front)
    {entries : List WriteEffects.Witness.Entry} (written : WriteEffects.Witness.native? ctx.image ctx.source events
      (HintQueueReaders.freshDemand (release execution preset).1).readers = some entries)
    {six : WriteEffects.Witness.SixTables entries ctx.source.host ctx.target.host}
    (builtSix : WriteEffects.Witness.sixTables? entries ctx.source.host ctx.target.host = some six)
    (cap : WriteEffects.Witness.EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host))
    {plan : Table F} (builtPlan : WriteEffects.Witness.sliceTable? ctx.source.host ctx.target.host entries (.empty F) = some plan) :
    let run := release execution preset
    let data := ProverData.empty F
    let metadata := WriteEffects.Witness.Metadata.table run.1 (HintQueueReaders.freshDemand run.1).readers written data
    (observedRows execution preset).suffix = front ++ fundedSuffix six data (effectMiddle cap data metadata) (outgoingTables (ctx := ctx) run.1 data)
      [plan,WriteEffects.closeTable ctx.source ctx.target events data] := by
  intro run data metadata
  let hint := ProverHint.empty F
  let raw := observedRows execution preset
  have done : observed? ctx events = some raw := (Option.some_get _).symm
  obtain ⟨other,found,n⟩ := admissibleExecution_routeMixedRows run.1
  have count : rows.length = events.length := Option.some.inj (found.symm.trans routed) ▸ n
  obtain ⟨groups,out,pass,ending,len,cuts⟩ := retirements?_of_admissible run.1 routed
  have groupEq := congrArg Prod.fst (Option.some.inj (pass.symm.trans (observedRows_retirements execution preset)))
  have samePackets : observedPackets groups = packets := by
    change groups = raw.retirements at groupEq
    rw [groupEq]
    exact (observedRows_history execution preset routed received).2
  have family := clientFamily?_of_cuts run routed data hint ending len count cuts
  rw [samePackets] at family
  have paid := observationTables?_of_cuts run routed data hint ending len cuts samePackets builtFront written builtSix cap builtPlan
  rw [observed?,pass] at done
  dsimp only [Bind.bind] at done
  rw [family,Option.bind_some,paid,Option.bind_some] at done
  obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp done
  exact congrArg ObservedRows.suffix (Option.some.inj put).symm

private theorem suffix_registered :
    (observedRows execution preset).suffix.map Table.component = WriteObservationAssembly.tables ctx.source ctx.target := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,prepared,_⟩ := observedRows_correct execution preset
  exact prepared.registered

/-- Canonicalize all funded original components and append the nineteen generated observations. -/
def observedWitness : EnsembleWitness (NativeShard.observer ctx) :=
  let actual := observedRows execution preset
  let original := EnsembleWitness.ofTables (base ctx.image ctx.source ctx.target (targetToken ctx.target))
    actual.original.tables ctx.header (observedRows_correct execution preset).2.1
  withPublicChecks (WriteObservationAssembly.build original actual.suffix (suffix_registered execution preset))

/-- Install the remaining declaration table, commitment assertions and resource checks. -/
def nativeWitness : EnsembleWitness (NativeShard.assembly ctx) :=
  NativeShard.statementWitness (ctx := ctx) execution (observedWitness execution preset) (.empty F)

attribute [local irreducible] base WriteGeneratedByteClients.supervisor
  WriteObservationAssembly.build withPublicChecks NativeShard.statementWitness

/-- A semantic observer certificate over the emitted suffix yields exactly the executable
118-table witness. This identifies the starting witness of downstream spatial replacements. -/
theorem nativeWitness_eq_funded {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    {packets : List WriteObservations.Packet}
    (received : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    {entries : List WriteEffects.Witness.Entry}
    (written : WriteEffects.Witness.native? ctx.image ctx.source events
      (HintQueueReaders.freshDemand (execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native))).readers = some entries)
    {suffix : List (Table F)} (emitted : (observedRows execution preset).suffix = suffix)
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix) :
    nativeWitness execution preset = NativeShard.fundedWitness (ctx := ctx) execution
      (preset.trans InstalledAssembly.fixedProviderPreset_le_native) routed (.empty F) (.empty F) packets prepared := by
  let actual := observedRows execution preset
  let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    ⟨execution.1.1.mono bounds,execution.1.2⟩
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  obtain ⟨_,layout,rs,route,ps,read,_,_,es,wrote,_,cells,_⟩ := observedRows_correct execution preset
  have sameRows := Option.some.inj (route.symm.trans routed)
  have samePackets := Option.some.inj (read.symm.trans received)
  have sameEntries := Option.some.inj (wrote.symm.trans written)
  cases sameRows.symm
  cases samePackets.symm
  cases sameEntries.symm
  subst suffix
  let built := EnsembleWitness.ofTables (base ctx.image ctx.source ctx.target (targetToken ctx.target))
    actual.original.tables ctx.header layout
  let reads := WriteGeneratedByteClients.demand run routed (targetToken ctx.target) data hint ctx.header packets actual.suffix
  let bounded := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  let typed := WriteGeneratedByteClients.reads run routed (targetToken ctx.target) data hint ctx.header packets bounded actual.suffix prepared.byteReads
  let canonical := NativeShard.supervisorFromReads run routed (targetToken ctx.target) data hint ctx.header packets reads typed
  have same : built = canonical := by
    apply EnsembleWitness.eq_of_cells
    · exact (NativeShard.supervisorFromReads_header run routed (targetToken ctx.target) data hint ctx.header packets reads typed).symm
    · calc
        built.tables.map Table.table = actual.original.tables.map Table.table := by
          simp only [built,EnsembleWitness.ofTables_tables,withDerivedData_map_table]
        _ = canonical.tables.map Table.table := cells
  let full := NativeShard.fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
  show nativeWitness execution preset = full
  change NativeShard.statementWitness (ctx := ctx) execution (withPublicChecks (WriteObservationAssembly.build built actual.suffix _)) data =
      NativeShard.statementWitness (ctx := ctx) execution (withPublicChecks (WriteObservationAssembly.build canonical actual.suffix _)) data
  rw [same]

/-- All 118 computed arrays satisfy their circuits, the complete signed Byte ledger
balances, and the sixteen declaration lanes pay their actual commitment reads. -/
theorem nativeWitness_checked :
    let w := nativeWitness execution preset
    w.publicInput = ctx.header ∧ w.Constraints ∧ LogUpBalanced (w.interactionsWith byte) ∧
      CheckedLedger (w.interactionsWith decl) (CommitmentReaders.sites execution.1.1) := by
  intro w
  obtain ⟨_,_,_,routed,packets,received,_,_,_,written,prepared,_⟩ := observedRows_correct execution preset
  let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  have installed := nativeWitness_eq_funded execution preset routed received written rfl prepared
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  have rowsChecked := NativeShard.fundedWitness_rows (ctx := ctx) execution bounds routed data hint packets prepared
  dsimp only [w]
  rw [installed]
  exact ⟨rowsChecked.1,rowsChecked.2,
    (NativeShard.fundedWitness_byte (ctx := ctx) execution bounds routed data hint packets prepared).1,
    NativeShard.fundedWitness_declarations (ctx := ctx) execution bounds routed data hint packets prepared⟩

end SP1Clean.TraceGen.SparseTape
