module

import SP1Clean.Export.CumulativeStatement
public import SP1Clean.Export.NativeShardSourceCells
public import SP1Clean.Export.SpatialCumulativeResources
public import SP1Clean.Export.SpatialReadBlock
public import SP1Clean.Export.OrderedSnapshotCompilation
import SP1Clean.Export.OrderedSnapshotSources

/-! # Cumulative read charges from the compiled spatial dispatcher

The chronological WRITE entries determine the guarded input cells of the retained dispatcher.
Their active payload lengths count precisely the bytes charged by the mixed execution. The two
installed cumulative ledgers include the physical padding and the initial and final state.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteSourceRegistry WriteObservationAssembly WriteEffects WriteEffects.Witness CumulativeBudget
attribute [local instance 2000] FiniteField.instDecidableEq

/-- Exact work, capacity and the two full raw ledgers of the public read-byte installation. -/
structure ReadCharges (ctx : InstalledAssembly.Context) (events : List ExecutionEvent)
    (w : EnsembleWitness (withEventCounter ctx)) : Prop where
  dispatchHeight : ((dispatchSlot ctx).table w).table.length = WitnessGeneration.demandHeight (events.countP WriteObservations.isWriteCall)
  height : ((dispatchSlot ctx).table w).table.length ≤ 2^16
  reads : activeReads (CumulativeInstallation.readSource _ (dispatchSlot ctx) w) =
    executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes
  within : activeReads (CumulativeInstallation.readSource _ (dispatchSlot ctx) w) ≤ ctx.limits.readBytes
  width : activeReads (CumulativeInstallation.readSource _ (dispatchSlot ctx) w) < 2^48
  /-- Every enabled charge carries the genuine canonical unsigned size. -/
  amounts : ∀ r ∈ CumulativeInstallation.sourceRows _ (dispatchSlot ctx) w, r.2 = 1 → Address.Bounded r.1.payloadLength
  charge : let full := CumulativeInstallation.compile _ (dispatchSlot ctx) w ctx.limits.readBytes
    CheckedLedger (full.interactionsWith (chargeChannel (CumulativeInstallation.names (withEventCounter ctx))).toRaw)
      (2 * ((dispatchSlot ctx).table w).table.length)
  state : let full := CumulativeInstallation.compile _ (dispatchSlot ctx) w ctx.limits.readBytes
    CheckedLedger (full.interactionsWith (stateChannel (CumulativeInstallation.names (withEventCounter ctx))).toRaw)
      (2 * (((dispatchSlot ctx).table w).table.length + 1))

/-- The physical dispatcher occupies the ninth observer slot, with its actual generated input arrays. -/
theorem observation_dispatch_cells {events : List ExecutionEvent} (data : ProverData SP1Field)
    {source target : ExecutionSnapshot} {entries : List Entry}
    (front : List (Table SP1Field)) (registered : front.map Table.component = (tables source target).take 5)
    (s : SixTables entries source.host target.host) (cap : EffectFits events entries (.fromEndpoints source.host target.host))
    (metadata : Table SP1Field) (hints plans : List (Table SP1Field)) :
    ((front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans).map Table.table)[8]? =
      some (dispatchTable (inputs entries).dispatches data cap.dispatches).table := by
  have size : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
  rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,size]; decide),List.length_map,size]
  rfl

private theorem dispatcher_length {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {readers : WriteAllocation.Readers}
    {entries : List Entry} (located : entries = events.zipIdx.filterMap (fun (e,i) => position image source events readers e i))
    {entry : Entry} (mem : entry ∈ entries) :
    entry.dispatch.payloadLength = Address.ofNat entry.packet.1.toNat := by
  rw [located] at mem
  obtain ⟨⟨event,cut⟩,atCut,emitted⟩ := List.mem_filterMap.mp mem
  have present := List.mk_mem_zipIdx_iff_getElem?.mp atCut
  have active := (native_position_active run readers present).1
  change Witness.position image source events readers event cut = some entry at emitted
  rw [emitted] at active
  cases event with
  | ordinary => contradiction
  | syscall call =>
    obtain ⟨_,_,_,_,_,_,row,_,_,_,_,_,seen,packet,dispatch,_⟩ :=
      native_position run readers present (of_decide_eq_true active.symm)
    cases Option.some.inj (emitted.symm.trans seen)
    rw [packet,dispatch]
    rfl

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) (data : ProverData SP1Field)

include execution bounds in
private theorem charges_from_rows (w : EnsembleWitness (withEventCounter ctx))
    {entries : List Entry} {readers : WriteAllocation.Readers}
    (emitted : native? ctx.image ctx.source events readers = some entries)
    (source : CumulativeInstallation.sourceRows _ (dispatchSlot ctx) w = WitnessGeneration.guardedRows (inputs entries).dispatches) :
    ReadCharges ctx events w := by
  let run := execution.1.1.mono bounds
  obtain ⟨actual,built,located,observed,_,count,_,valid⟩ := native_inputs run readers
  cases Option.some.inj (emitted.symm.trans built)
  have work := (WriteObservations.packets_cost run.1.2 observed).1
  have limit := execution.1.1.2.2.1 .readBytes
  have limitWidth := bounds.2.2.1.trans_lt (by decide : SP1Prime - 1 < 2^48)
  have lengths : ∀ e ∈ entries, Address.toNat e.dispatch.payloadLength = e.packet.1.toNat := by
    intro e mem
    rw [dispatcher_length run located mem]
    apply Address.toNat_ofNat
    have cost : e.packet.1.toNat ≤ WriteObservations.requestedBytes (inputs entries).packets :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : WriteObservations.Packet => r.1.toNat) (List.mem_map_of_mem (f := Entry.packet) mem))
    exact cost.trans_lt (work ▸ limit.trans_lt limitWidth)
  have active : (WitnessGeneration.guardedRows (F := SP1Field) (inputs entries).dispatches).filter (fun r => decide (r.2 = 1)) =
      (inputs entries).dispatches.map (fun r => (r,1)) := by
    simp [WitnessGeneration.guardedRows,List.filter_map,Function.comp_def]
  have reads : activeReads (CumulativeInstallation.readSource _ (dispatchSlot ctx) w) =
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes := by
    rw [← CumulativeInstallation.sum_stamps,CumulativeInstallation.stamps,source,active]
    refine Eq.trans ?_ work
    simp only [inputs,WriteObservations.requestedBytes,List.map_map,Function.comp_def]
    exact congrArg List.sum (List.map_congr_left lengths)
  have within := reads.trans_le limit
  have width := within.trans_lt limitWidth
  obtain ⟨packets,got,_,ceiling,_⟩ := admissible_placement_heights run (.refl _)
  cases Option.some.inj (observed.symm.trans got)
  have size := congrArg List.length source
  simp only [CumulativeInstallation.sourceRows,List.length_map,WitnessGeneration.guardedRows_length] at size
  have packetCount := WriteObservations.packets_length observed
  rw [packetCount,← count] at ceiling
  have height : ((dispatchSlot ctx).table w).table.length ≤ 2^16 := size.le.trans ceiling
  have honest := WitnessGeneration.guardedRows_all (F := SP1Field) (Dispatch.Valid (p := SP1Prime)) valid.dispatches
  have bits : ∀ x ∈ CumulativeInstallation.readSource _ (dispatchSlot ctx) w, IsBool x.2 := by
    intro x mem
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp mem
    rw [source] at used
    exact (honest row used).1
  have bounded : ∀ r ∈ CumulativeInstallation.sourceRows _ (dispatchSlot ctx) w, r.2 = 1 → Address.Bounded r.1.payloadLength := by
    rw [source]
    intro r mem one
    obtain ⟨_,_,_,_,_,_,_,_,_,sum,_⟩ := (honest r mem).2 one
    exact sum.2.1
  obtain ⟨charge,state⟩ := CumulativeInstallation.compile_funded_of_bits _ (dispatchSlot ctx) w ctx.limits.readBytes bits width bounded
  obtain ⟨chargeSize,stateSize⟩ := CumulativeInstallation.compile_cost _ (dispatchSlot ctx) w ctx.limits.readBytes
  have small : 2 * (2^16 + 1) < SP1Prime := by decide
  exact ⟨size.trans (congrArg _ count),height,reads,within,width,bounded,CheckedLedger.of_size_lt chargeSize (by omega) charge,
    CheckedLedger.of_size_lt stateSize (by omega) state⟩

private theorem source_from_cells (w : EnsembleWitness (withEventCounter ctx)) (xs : List (Dispatch SP1Field)) (fit)
    (cells : ((dispatchSlot ctx).table w).table = (dispatchTable xs data fit).table) :
    CumulativeInstallation.sourceRows _ (dispatchSlot ctx) w = WitnessGeneration.guardedRows xs := by
  let t := (dispatchSlot ctx).table w
  change t.table.map (fun cells => dispatchComponent.rowInput (Environment.fromArray cells t.data)) = _
  rw [show t.table = _ from cells]
  exact Table.build_inputs dispatchComponent _ _ _ ((WitnessGeneration.guardedRows_length xs).le.trans fit)
    trivial (dispatchComponent.inputData_consistent _ data) t.data

/-- The observer suffix after the five replaced read roles keeps its authentic generated arrays. -/
theorem installed_observer_cells (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block) (roles added)
    (i : ℕ) (afterPacket : 103 ≤ i) (inside : i < 118) :
    let spatial := install ctx w b.previous b.added roles added
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    (full.tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  intro spatial full
  have size : (spatial.tables.map Table.table).length = 120 := (List.length_map ..).trans (spatial.same_length.symm.trans (table_count ctx))
  rw [show full.tables.map Table.table = _ from ProgramCounterInstallation.compile_arrays ..,
    List.getElem?_append_left (by omega)]
  exact install_retained ctx w b.previous b.added roles added i inside (.inr afterPacket)

attribute [local irreducible] OrderedGaps.assembly SpatialReads.assembly ProgramCounterInstallation.compile
  install OrderedGaps.withSnapshots fundedWitness NativeShard.assembly withDeclarations withFundedDeclarations
  WriteSourceRegistry.base WriteObservationAssembly.build WriteObservationAssembly.preprocessing

/-- Every generated observer array beyond the packet prefix survives the snapshot,
packet and event-counter installations at its original physical position. -/
theorem compiled_observer_cell {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) (roles added) {i : ℕ} {cells : List (Array SP1Field)}
    (after : packetComponents.length ≤ i) (found : (suffix.map Table.table)[i]? = some cells) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added roles added
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    (full.tables.map Table.table)[(packetWindow ctx).start + i]? = some cells := by
  intro initial ordered spatial full
  have size : suffix.length = 19 := (List.length_map ..).symm.trans (congrArg List.length prepared.registered)
  have inside := (List.getElem?_eq_some_iff.mp found).1
  rw [List.length_map, size] at inside
  change 5 ≤ i at after
  have placed := installed_observer_cells ordered b roles added (98 + i) (by omega) (by omega)
  have kept := observer_cell_retained ctx (execution.1.1.mono bounds) routed data hint packets initial i
  refine placed.trans (kept.trans ?_)
  unfold initial fundedWitness
  exact assembled_suffix_cells (ctx := ctx) execution data _ _ _ found

/-- The physical dispatcher of the constructed witness charges the original execution and
funds both new cumulative buses at their real heights. -/
theorem compiled_read_charges {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) (roles added) {readers : WriteAllocation.Readers} (emitted : native? ctx.image ctx.source events readers = some entries)
    {streams : WriteStreams} (cap : EffectFits events entries streams)
    (found : (suffix.map Table.table)[8]? = some (dispatchTable (inputs entries).dispatches data cap.dispatches).table) :
    let original := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets original
    let spatial := install ctx ordered b.previous b.added roles added
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    ReadCharges ctx events full := by
  intro original ordered spatial full
  apply charges_from_rows execution bounds full emitted
  apply source_from_cells data full _ cap.dispatches
  have generated := compiled_observer_cell (ctx := ctx) execution bounds data routed hint packets prepared
    b roles added (i := 8) (by decide) found
  exact Option.some.inj (((dispatchSlot ctx).rows_lookup full).symm.trans generated)

end SP1Clean.Export.NativeShard.SpatialReads
