module

public import SP1Clean.Export.SpatialCumulativeResources
public import SP1Clean.Export.CumulativeCompilation
public import SP1Clean.Export.OrderedSnapshotCompilation

/-! # Preserving original protocol occurrences across spatial witness construction

Rebuilding the Memory boundaries and snapshot clients, replacing the five WRITE tables,
and appending the two spatial tables leave all other registered protocols unchanged.
The event and cumulative counters then retain the full earlier ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary SnapshotMemoryEnsemble OrderedMemoryGapProviders
variable {ctx : InstalledAssembly.Context} {ch : RawChannel SP1Field}

/-- Channels retained when the three Memory boundaries, finalizers and snapshot clients are rebuilt. -/
structure SnapshotLedgerScope (ctx : InstalledAssembly.Context) (ch : RawChannel SP1Field) : Prop where
  /-- The original register, RAM and terminal providers. -/
  original : ∀ id, ch ∉ (viewFor (p := SP1Prime) ctx.source.sail.memorySnapshot id).component.circuit.channels
  /-- The published register and RAM finalizers and their terminal. -/
  finals : ∀ c ∈ OrderedGaps.finalComponents, ch ∉ c.circuit.channels
  /-- The extra rank-pair message added to the three original source providers. -/
  gap : ch ≠ (OrderedMemoryGap.channel (p := SP1Prime)).toRaw
  /-- The endpoint membership sources, checkers and target membership tables. -/
  clients : ∀ (role : SnapshotClients.Role) (ram : Bool),
    ch ∉ (WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram)).circuit.channels

/-- Fixed component scopes that also retain the ledger across packet replacement and spatial opening. -/
structure RetainedLedger (ctx : InstalledAssembly.Context) (ch : RawChannel SP1Field) : Prop extends SnapshotLedgerScope ctx ch where
  /-- The five replaced tables at the original WRITE read window. -/
  packet : ∀ c ∈ packetComponents, ch ∉ c.circuit.channels
  /-- The appended quiet opening and fixed-word membership source. -/
  added : ∀ c ∈ extra ctx, ch ∉ c.circuit.channels

private theorem empty_of_components {cs : List (Component SP1Field)} {ts : List (Table SP1Field)}
    (roles : ts.map Table.component = cs) (outside : ∀ c ∈ cs, ch ∉ c.circuit.channels) :
    ts.flatMap (·.interactionsWith ch) = [] :=
  List.flatMap_eq_nil_iff.mpr fun t mem => t.interactionsWith_nil_of_channel_not_mem
    (outside _ (roles ▸ List.mem_map_of_mem mem))

attribute [local irreducible] NativeShard.assembly

private theorem SnapshotLedgerScope.boundary (scope : SnapshotLedgerScope ctx ch)
    (w : EnsembleWitness (NativeShard.assembly ctx)) (ts : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits)
    (opens : List (QuietOpening.Inputs SP1Field)) :
    (OrderedGaps.install ctx w ts data fits opens).interactionsWith ch = w.interactionsWith ch := by
  let s := ctx.source.sail.memorySnapshot
  let next := OrderedGaps.install ctx w ts data fits opens
  have head := empty_of_components (ts := w.tables.take 6)
    (show _ = _ by rw [List.map_take,w.tables_map_component,OrderedGaps.boundary_prefix]) (ch := ch) (by
      intro c mem
      rcases List.mem_append.mp mem with original | terminal
      · obtain ⟨id,_,rfl⟩ := List.mem_map.mp original
        exact scope.original id
      · exact scope.finals c terminal)
  have gapRoles : (gapTables s ts data fits opens).map Table.component =
      OrderedGaps.gapComponents s := gapTables_components s ts data fits opens
  have gaps := empty_of_components gapRoles (ch := ch) (by
    intro c used seen
    obtain ⟨id,_,rfl⟩ := List.mem_map.mp used
    exact (OrderedGaps.provider_channels s id seen).elim (scope.original id) scope.gap)
  have finals := empty_of_components (OrderedGaps.finalTables_components ts data fits) scope.finals
  have later := congrArg (List.flatMap (fun t : Table SP1Field => t.interactionsWith ch)) (List.take_append_drop 6 w.tables)
  rw [List.flatMap_append,head,List.nil_append] at later
  have verifier : next.verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
    change (NativeShard.assembly ctx).verifierOperations.interactionValuesWith ch next.data.publicEnvironment =
      (NativeShard.assembly ctx).verifierOperations.interactionValuesWith ch w.data.publicEnvironment
    apply Operations.interactionValuesWith_congr
    rfl
  change next.verifierInteractionsWith ch ++ next.tables.flatMap _ = w.verifierInteractionsWith ch ++ _
  rw [verifier]
  simp only [next,OrderedGaps.install,EnsembleWitness.ofTables_tables,withDerivedData_interactionsWith,List.flatMap_append]
  change _ ++ ((gapTables s ts data fits opens).flatMap _ ++ _) = _
  rw [gaps,finals,List.nil_append,List.nil_append,later]
  rfl

/-- Rebuilding snapshot clients and the counted Memory boundaries retains every prior
occurrence on the other protocols, before any packet tables are replaced. -/
theorem SnapshotLedgerScope.ordered (scope : SnapshotLedgerScope ctx ch)
    {events : List ExecutionEvent} (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx)) :
    (OrderedGaps.withSnapshots ctx run routed data hint packets w).interactionsWith ch = w.interactionsWith ch := by
  unfold OrderedGaps.withSnapshots
  exact (scope.boundary ..).trans (SnapshotClients.install_other_ledger ctx run routed data hint _ w ch scope.clients)

/-- Replacing the WRITE packet window, appending the quiet providers and installing the event
counter retain each occurrence of a prior channel absent from both small windows. -/
theorem event_prior (ctx : InstalledAssembly.Context) (ordered : EnsembleWitness (OrderedGaps.assembly ctx))
    (block added : List (Table SP1Field)) (roles : block.map Table.component = packetComponents)
    (extraRows : added.map Table.component = extra ctx) (ch : RawChannel SP1Field)
    (registered : ch ∈ (NativeShard.assembly ctx).channels)
    (packets : ∀ c ∈ packetComponents, ch ∉ c.circuit.channels) (extraOff : ∀ c ∈ extra ctx, ch ∉ c.circuit.channels) :
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    event.interactionsWith ch = ordered.interactionsWith ch := by
  intro spatial event
  have present : ch ∈ (assembly ctx).channels := channel_of_native ctx registered
  have retired := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events ch present
  have same := retain_ledger ctx ordered block added roles extraRows ch
    ((empty_of_components (original_packet_window ctx ordered) packets).trans (empty_of_components roles packets).symm)
  rw [empty_of_components extraRows extraOff,List.append_nil] at same
  exact retired.trans same

/-- The spatial replacement and both counter installations retain every original occurrence,
in order and with its original multiplicity, on any registered channel with these fixed scopes. -/
theorem RetainedLedger.compiled (scope : RetainedLedger ctx ch) (registered : ch ∈ (NativeShard.assembly ctx).channels)
    {events : List ExecutionEvent} (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx)) (block added : List (Table SP1Field))
    (roles : block.map Table.component = packetComponents) (extraRows : added.map Table.component = extra ctx) :
    let ordered := OrderedGaps.withSnapshots ctx run routed data hint packets w
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith ch = w.interactionsWith ch := by
  intro ordered spatial event full
  have registry : ch ∈ (assembly ctx).channels := channel_of_native ctx registered
  have counted := CumulativeInstallation.compile_prior (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes ch (List.mem_cons_of_mem _ registry)
  refine (counted.trans (event_prior ctx ordered block added roles extraRows ch registered scope.packet scope.added)).trans ?_
  exact scope.toSnapshotLedgerScope.ordered run routed data hint packets w

end SP1Clean.Export.NativeShard.SpatialReads
