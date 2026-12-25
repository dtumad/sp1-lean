module

public import SP1Clean.Export.SpatialHintReadCapacity
public import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.OrderedSnapshotSources

/-! # Physical heights of the mixed refresh and ordinary observation tables

Each mixed execution generates the Memory and State refresh inventories independently.
The ordinary observation consumer has one scheduled row per routed ordinary event
before padding. The same three committed arrays survive spatial installation and
Byte provider regeneration.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WitnessGeneration
open WriteObservationAssembly WriteProbe WriteProbe.AccessInventory
variable {ctx : InstalledAssembly.Context}

/-- Every original client keeps its full physical height when the Byte banks are rebuilt. -/
theorem originalTable_length_replace (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w)) (i : Fin 98) (outside : i.val < 32 ∨ 55 ≤ i.val) :
    (originalTable ctx (ByteFunding.replace ctx w typed) i).length = (originalTable ctx w i).length := by
  apply original_height_of_cells
  rw [ByteFunding.slot_arrays ctx w typed _ outside,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [← w.same_length,withCumulativeResources_count]; omega)]
  rfl

/-- The physical Byte widths of memory refresh, state refresh and ordinary observation are
six, six and four, respectively. All three heights include their own demand padding. -/
@[expose] noncomputable def refreshObservationCost (w : EnsembleWitness (withCumulativeResources ctx)) : ℕ :=
  6 * (originalTable ctx w 55).length + 6 * (originalTable ctx w 56).length + 4 * (originalTable ctx w 90).length

/-- Height-weighted cost of these three clients is preserved under the final bank generation. -/
theorem refreshObservationCost_replace (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w)) :
    refreshObservationCost (ByteFunding.replace ctx w typed) = refreshObservationCost w := by
  unfold refreshObservationCost
  rw [originalTable_length_replace w typed 55 (by decide),originalTable_length_replace w typed 56 (by decide),
    originalTable_length_replace w typed 90 (by decide)]

variable {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

/-- The actual compiled heights in slots 55, 56 and 90, and their combined release-preset bound. -/
theorem compiled_refresh_observation (block added : List (Table SP1Field)) (roles extra) :
    let bounds := InstalledAssembly.nativeBounds preset
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    let inputs := mixed.map MixedCompiledRow.bumpInput
    (originalTable ctx full 55).length = demandHeight (MixedBumpInput.memoryRows inputs).length ∧
      (originalTable ctx full 56).length = demandHeight (MixedBumpInput.stateRows inputs).length ∧
      (originalTable ctx full 90).length = demandHeight (events.countP ExecutionEvent.isOrdinary) ∧
      refreshObservationCost full ≤ 71303168 := by
  intro bounds run initial ordered spatial event full inputs
  have retained (i : Fin 98) (later : 6 ≤ i.val) (other : SnapshotClients.roleAt i.val = none) :
      (full.tables.map Table.table)[i.val]? = (initial.tables.map Table.table)[i.val]? :=
    (cumulative_original_cells ctx event i).trans ((event_original_cells ctx ordered block added roles extra i).trans
      (OrderedGaps.retained_arrays ctx run.1 routed data hint packets initial i.val later other))
  have mem := (retained 55 (by decide) (by decide)).trans
    (funded_source_arrays (ctx := ctx) execution bounds routed data hint packets prepared .refresh)
  have state := (retained 56 (by decide) (by decide)).trans
    (funded_control_cells (ctx := ctx) execution bounds routed data hint packets prepared .stateBump)
  have obs := (retained 90 (by decide) (by decide)).trans
    (funded_host_cells (ctx := ctx) execution bounds routed data hint packets prepared (.observation 0))
  have memoryHeight : (originalTable ctx full 55).length = demandHeight (MixedBumpInput.memoryRows inputs).length :=
    (original_height_of_cells mem).trans (InstalledAssembly.bumpTables_registerLength _ _ _ _ _)
  have stateHeight : (originalTable ctx full 56).length = demandHeight (MixedBumpInput.stateRows inputs).length :=
    (original_height_of_cells state).trans (InstalledAssembly.bumpTables_stateLength _ _ _ _ _)
  have obsHeight : (originalTable ctx full 90).length = demandHeight (events.countP ExecutionEvent.isOrdinary) :=
    (original_height_of_cells obs).trans (WriteMixedHostTables.observation_height run.1 data)
  obtain ⟨items,emitted,_,memRows,stateRows,_⟩ := admissibleExecution_mixedBumpInventory run.1
  rw [routeBumpInputs?,routed,Option.map_some] at emitted
  obtain rfl := Option.some.inj emitted
  have cpu : events.length ≤ 2^21 := execution.1.1.work.1.trans preset.1
  have memoryBound : demandHeight (MixedBumpInput.memoryRows inputs).length ≤ 2^23 :=
    demandHeight_le_pow (memRows.trans (by omega))
  have stateBound : demandHeight (MixedBumpInput.stateRows inputs).length ≤ 2^21 := demandHeight_le_pow (stateRows.trans cpu)
  have obsBound : demandHeight (events.countP ExecutionEvent.isOrdinary) ≤ 2^21 := demandHeight_le_pow (List.countP_le_length.trans cpu)
  refine ⟨memoryHeight,stateHeight,obsHeight,?_⟩
  rw [refreshObservationCost,memoryHeight,stateHeight,obsHeight]
  omega

end SP1Clean.Export.NativeShard.SpatialReads
