module

public import SP1Clean.Export.NativeShardExitFunding
public import SP1Clean.Export.SpatialByteFunding
public import SP1Clean.Export.SpatialRetainedLedgers

/-! # The public Exit ledger after spatial installation and Byte funding

The source snapshots, final memory checks, and the replaced and appended WRITE
tables are all silent on Exit. The complete physical ledger therefore keeps
its original signed balance and field-fitting occurrence count.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteProbe SnapshotMemoryEnsemble

private theorem silent (c : Component SP1Field) (names : "SP1Exit" ∉ c.circuit.channels.map RawChannel.name) :
    exitChannel.toRaw ∉ c.circuit.channels := fun member => names (List.mem_map_of_mem member)

private theorem source_silent (ctx : InstalledAssembly.Context) (id : TableId) :
    exitChannel.toRaw ∉ (viewFor (p := SP1Prime) ctx.source.sail.memorySnapshot id).component.circuit.channels := by
  cases id <;> apply silent
  case registers =>
    change "SP1Exit" ∉ (ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _
    rw [MemorySnapshot.registerTable]
    exact of_decide_eq_true rfl
  all_goals exact of_decide_eq_true rfl

private theorem finals_silent (c : Component SP1Field) (used : c ∈ OrderedGaps.finalComponents) : exitChannel.toRaw ∉ c.circuit.channels := by
  simp only [OrderedGaps.finalComponents,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl|rfl <;> apply silent <;> exact of_decide_eq_true rfl

private theorem clients_silent (ctx : InstalledAssembly.Context) (role : SnapshotClients.Role) (ram : Bool) :
    exitChannel.toRaw ∉ (WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram)).circuit.channels := by
  cases role <;> cases ram <;> apply silent
  all_goals first | exact of_decide_eq_true rfl | change "SP1Exit" ∉ [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name]
  rw [MemorySnapshot.registerTable]
  exact of_decide_eq_true rfl

private theorem packet_silent (c : Component SP1Field) (used : c ∈ packetComponents) : exitChannel.toRaw ∉ c.circuit.channels := by
  simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl|rfl|rfl|rfl <;> apply silent <;> exact of_decide_eq_true rfl

private theorem extra_silent (ctx : InstalledAssembly.Context) (c : Component SP1Field) (used : c ∈ extra ctx) : exitChannel.toRaw ∉ c.circuit.channels := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl|rfl <;> apply silent
  all_goals
    change "SP1Exit" ∉ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _
    rw [QuietOpening.source,ByteMemory.wordTable]
    exact of_decide_eq_true rfl

/-- Every component changed by the spatial installation is silent on the public Exit protocol. -/
theorem exit_retained (ctx : InstalledAssembly.Context) : RetainedLedger ctx exitChannel.toRaw :=
  ⟨⟨source_silent ctx,finals_silent,ne_of_apply_ne RawChannel.name (by decide),clients_silent ctx⟩,packet_silent,extra_silent ctx⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  CumulativeInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- The canonical Exit count and balance survive the six spatial read roles, the fixed-word source,
the event and read counters, and every regeneration of the final Byte providers. -/
theorem compiled_exit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (block added : List (Table SP1Field)) (roles extraRows) :
    let bounds := InstalledAssembly.nativeBounds preset
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    let sites := WriteMixedExitLedger.occurrences ctx.source ctx.target rows
    CheckedLedger (full.interactionsWith exitChannel.toRaw) sites ∧
      ∀ typed, CheckedLedger ((ByteFunding.replace ctx full typed).interactionsWith exitChannel.toRaw) sites := by
  intro bounds run initial ordered spatial event full sites
  have actual := (exit_retained ctx).compiled (exit_registered ctx) run.1 routed data hint packets initial block added roles extraRows
  have original := fundedWitness_exit (ctx := ctx) execution preset routed data hint packets prepared
  have checked : CheckedLedger (full.interactionsWith exitChannel.toRaw) sites :=
    Eq.mpr (congrArg (fun xs => CheckedLedger xs sites) actual) original
  refine ⟨checked,fun typed => ?_⟩
  have preserved := ByteFunding.other_ledger ctx full typed exitChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide))
  exact Eq.mpr (congrArg (fun xs => CheckedLedger xs sites) preserved) checked

end SP1Clean.Export.NativeShard.SpatialReads
