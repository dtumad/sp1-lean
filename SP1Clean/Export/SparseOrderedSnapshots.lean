module

public import SP1Clean.Export.OrderedSnapshotCompilation
public import SP1Clean.Export.SparseObservedWitness

/-! # The twelve ordered spatial Memory slots from the shared sparse history

Source gaps and target checks use the same sorted terminals. The six fixed readers are
counted from their actual initializer and checker interactions, while quiet openings
supply the counts of the three leading gap-aware rows. Both halves are installed
against the public observed shard without repeating the retirement traversal.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export
open WriteProbe WriteProbe.SparseBoundary NativeShard
private abbrev Endpoint := Table SP1Field × Table SP1Field × Table SP1Field

/-- Ordered terminals and openings shared by the snapshot replacement and spatial read block. -/
structure OrderedInputs where
  /-- Strictly ordered boundary keys, carrying the last physical Memory message at each key. -/
  ends : List (Terminal SP1Field)
  /-- The actual interval requests made by every WRITE packet. -/
  openings : List (QuietOpening.Inputs SP1Field)
  /-- Three source/target roles for both registers and RAM. -/
  clients : SnapshotClients.Role → Bool → Table SP1Field
  /-- Both rounded boundary table heights fit Clean's physical row indexing. -/
  fits : ∀ ram : Bool, WitnessGeneration.demandHeight (ends.filter (fun r => r.ram == ram)).length ≤ UInt64.size

private def endpointFamily (regs memory : Endpoint) (role : SnapshotClients.Role) (ram : Bool) : Table SP1Field :=
  let triple := if ram then memory else regs
  match role with
  | .source => triple.1
  | .check => triple.2.1
  | .target => triple.2.2

/-- Materialize the six snapshot memberships and target checkers from one terminal inventory.
Its physical inputs also determine the six ordered boundary rows and the spatial read block. -/
def orderedInputs? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent)
    (stream : List MemoryHistoryAccess) (packets : List WriteObservations.Packet)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) : Option OrderedInputs := do
  let snapshot := ctx.source.sail.memorySnapshot
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  let keys := registerRequests (!batch.isEmpty)
  let ends := terminals snapshot stream keys data hint
  if fits : ∀ ram : Bool, WitnessGeneration.demandHeight (ends.filter (fun r => r.ram == ram)).length ≤ UInt64.size then
    let regs ← WriteMixedFixedResources.endpointTables? snapshot ctx.target.sail.memorySnapshot false ends data
    let memory ← WriteMixedFixedResources.endpointTables? snapshot ctx.target.sail.memorySnapshot true ends data
    let openings := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (ends.map Terminal.key).toArray batch
    return ⟨ends,openings,endpointFamily regs memory,fits⟩
  else none

private theorem endpoint_registered (ctx : InstalledAssembly.Context) {ram : Bool} {ends : List (Terminal SP1Field)}
    {data : ProverData SP1Field} {out : Endpoint} (hit : WriteMixedFixedResources.endpointTables?
      ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot ram ends data = some out) :
    out.1.component = WriteMixedFixedResources.component ctx.image ctx.source ctx.target (.initial ram) ∧
    out.2.1.component = WriteMixedFixedResources.component ctx.image ctx.source ctx.target (.check ram) ∧
    out.2.2.component = WriteMixedFixedResources.component ctx.image ctx.source ctx.target (.final ram) := by
  dsimp only [WriteMixedFixedResources.endpointTables?] at hit
  split at hit
  · obtain ⟨a,first,b⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨z,last,h⟩ := Option.bind_eq_some_iff.mp b
    cases Option.some.inj h
    exact ⟨StaticTable.countedMembership?_component _ _ first,by cases ram <;> rfl,StaticTable.countedMembership?_component _ _ last⟩
  · contradiction

/-- Registration follows from every successful construction, including arbitrary candidate input. -/
theorem orderedInputs?_registered (ctx : InstalledAssembly.Context) (events : List ExecutionEvent)
    (stream : List MemoryHistoryAccess) (packets : List WriteObservations.Packet)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) {input : OrderedInputs}
    (made : orderedInputs? ctx events stream packets data hint = some input) :
    ∀ role ram, (input.clients role ram).component = WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram) := by
  dsimp only [orderedInputs?] at made
  split at made
  · obtain ⟨regs,r,more⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨mem,m,h⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj h
    have a := endpoint_registered ctx r
    have b := endpoint_registered ctx m
    intro role ram
    cases role <;> cases ram
    · exact a.1
    · exact b.1
    · exact a.2.1
    · exact b.2.1
    · exact a.2.2
    · exact b.2.2
  · contradiction

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)

private noncomputable def referenceInputs : OrderedInputs :=
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  let keys := registerRequests (!batch.isEmpty)
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events rows
  let ends := terminals ctx.source.sail.memorySnapshot stream keys data hint
  let openings := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (ends.map Terminal.key).toArray batch
  let fits := fun ram => terminal_count_fit ram ctx.source.sail.memorySnapshot stream keys (MixedMemoryHistory.canonical run.1 routed) data hint
  ⟨ends,openings,SnapshotClients.table ctx run.1 routed data hint keys,fits⟩

private theorem orderedInputs?_of_execution :
    orderedInputs? ctx events (MixedMemoryHistory.stream ctx.image ctx.source events rows) packets data hint =
      some (referenceInputs (ctx := ctx) run routed data hint packets) := by
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events rows
  let a := ctx.source.sail.memorySnapshot
  let ends := terminals a stream keys data hint
  let fits := fun ram => terminal_count_fit ram a stream keys (MixedMemoryHistory.canonical run.1 routed) data hint
  let regs := WriteMixedFixedResources.endpointTables?_of_execution run routed data hint keys false
  let mem := WriteMixedFixedResources.endpointTables?_of_execution run routed data hint keys true
  dsimp only [orderedInputs?]
  rw [dite_eq_left fits]
  dsimp only [Bind.bind]
  rw [regs,Option.bind_some,mem,Option.bind_some]
  congr 2
  funext role ram
  cases role <;> cases ram <;> rfl

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly

variable (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

/-- The physical inputs for the two coupled snapshot replacements, on the already generated tape. -/
@[expose] def ObservedRows.ordered? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (actual : ObservedRows) : Option OrderedInputs :=
  orderedInputs? ctx events (actual.retirements.flatMap Retirement.memory) (observedPackets actual.retirements) (.empty SP1Field) (.empty SP1Field)

private theorem computed {mixed : List MixedCompiledRow}
    (route : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {ps : List WriteObservations.Packet}
    (read : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some ps) :
    (observedRows execution preset).ordered? ctx events =
      some (referenceInputs (ctx := ctx) (execution.1.mono (InstalledAssembly.nativeBounds preset)) route (.empty SP1Field) (.empty SP1Field) ps) := by
  obtain ⟨stream,packets⟩ := observedRows_history execution preset route read
  rw [ObservedRows.ordered?,stream,packets]
  exact orderedInputs?_of_execution (execution.1.mono (InstalledAssembly.nativeBounds preset)) route _ _ ps

private theorem success : ((observedRows execution preset).ordered? ctx events).isSome := by
  obtain ⟨_,_,_,route,_,read,_⟩ := observedRows_correct execution preset
  exact Option.isSome_iff_exists.mpr ⟨_,computed execution preset route read⟩

/-- The actual ordered gap, finalizer and endpoint payloads. -/
@[expose] def orderedInputs : OrderedInputs := ((observedRows execution preset).ordered? ctx events).get (by exact success execution preset)

private theorem orderedInputs_eq {mixed : List MixedCompiledRow}
    (route : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {ps : List WriteObservations.Packet}
    (read : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some ps) :
    orderedInputs execution preset = referenceInputs (ctx := ctx) (execution.1.mono (InstalledAssembly.nativeBounds preset)) route (.empty SP1Field) (.empty SP1Field) ps :=
  Option.some.inj ((Option.some_get _).trans (computed execution preset route read))

/-- The split read block reuses exactly the ordered terminals installed on the native boundaries. -/
theorem orderedInputs_ends {mixed : List MixedCompiledRow}
    (route : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {ps : List WriteObservations.Packet}
    (read : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some ps) :
    (orderedInputs execution preset).ends = terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed)
      (registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events ps).isEmpty)) (.empty SP1Field) (.empty SP1Field) :=
  congrArg OrderedInputs.ends (orderedInputs_eq execution preset route read)

private theorem registered (role : SnapshotClients.Role) (ram : Bool) :
    ((orderedInputs execution preset).clients role ram).component =
      WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram) := by
  obtain ⟨_,_,_,route,_,read,_⟩ := observedRows_correct execution preset
  rw [orderedInputs_eq execution preset route read]
  apply SnapshotClients.table_component

attribute [local irreducible] orderedInputs nativeWitness OrderedGaps.install

/-- Install both endpoint roles and the leading six rows from precomputed components. -/
@[expose] def OrderedInputs.install (ctx : InstalledAssembly.Context) (input : OrderedInputs)
    (layout : ∀ role ram, (input.clients role ram).component = WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram))
    (base : EnsembleWitness (NativeShard.assembly ctx)) : EnsembleWitness (OrderedGaps.assembly ctx) :=
  OrderedGaps.install ctx (SnapshotClients.installTables ctx input.clients layout base) input.ends (.empty SP1Field) input.fits input.openings

/-- Rebuild the twelve ordered boundary slots of the same public, observed native witness. -/
@[expose] def orderedWitness : EnsembleWitness (OrderedGaps.assembly ctx) :=
  OrderedInputs.install ctx (orderedInputs (ctx := ctx) execution preset)
    (by exact registered (ctx := ctx) execution preset) (nativeWitness (ctx := ctx) execution preset)

/-- Every slot and the canonical header agree with the semantic spatial compiler on this
very same underlying witness and all computed WRITE packet cuts. -/
theorem orderedWitness_eq {mixed : List MixedCompiledRow}
    (route : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    {ps : List WriteObservations.Packet}
    (read : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some ps) :
    orderedWitness execution preset = OrderedGaps.withSnapshots ctx (execution.1.1.mono (InstalledAssembly.nativeBounds preset)) route (.empty SP1Field) (.empty SP1Field) ps
      (nativeWitness execution preset) := by
  have replaced : ∀ (input : OrderedInputs) (layout : ∀ role ram, (input.clients role ram).component =
        WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram)),
      input = referenceInputs (ctx := ctx) (execution.1.mono (InstalledAssembly.nativeBounds preset)) route (.empty SP1Field) (.empty SP1Field) ps →
      OrderedInputs.install ctx input layout (nativeWitness (ctx := ctx) execution preset) =
        OrderedGaps.withSnapshots ctx (execution.1.1.mono (InstalledAssembly.nativeBounds preset)) route (.empty SP1Field) (.empty SP1Field) ps (nativeWitness (ctx := ctx) execution preset) := by
    rintro _ _ rfl
    rfl
  exact replaced _ _ (orderedInputs_eq execution preset route read)

end SP1Clean.TraceGen.SparseTape
