module

public import SP1Clean.Export.BootPhysicalRegistry
import SP1Clean.Export.BootCompiledRows
import ToClean.Air.DemandHeightInterval

/-! # Public verifier rows for refresh, dispatch and host control

These tables keep their compiled cells through the supervisor's publication and resource
passes. Memory refresh and ECALL carry the original write-source ports. The other
components come from the control-table registry.
-/

public section

namespace SP1Clean.Export.BootControlRows
open Circuit Air.Flat Semantics Soundness Machine FormalModel FormalModel.Shard TraceGen BootExecution
open NativeShard NativeShard.SpatialReads WriteProbe.AccessInventory
attribute [local irreducible] Payload.assembly SpatialReads.assembly OrderedGaps.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources

/-- The context-independent refresh and host control components in physical order. -/
inductive Kind where
  | memoryBump | stateBump | haltPadding | ecall | halt | noop | hintLength (empty : Bool)
  deriving DecidableEq

/-- The control blocks in the order used to pack a verifier witness. -/
@[expose] def all : List Kind := [.memoryBump,.stateBump,.haltPadding,.ecall,.halt,.noop,.hintLength false,.hintLength true]

@[simp] theorem mem_all (k : Kind) : k ∈ all := by rcases k with _|_|_|_|_|_|(_|_) <;> decide

/-- The producing table also determines its installed position and component. -/
private def origin : Kind → Source ⊕ WriteMixedControlTables.Index
  | .memoryBump => .inl .refresh
  | .ecall => .inl (.host .ecall)
  | .stateBump => .inr .stateBump
  | .haltPadding => .inr .haltPadding
  | .halt => .inr .halt
  | .noop => .inr .noop
  | .hintLength empty => .inr (.hintLength empty)

/-- Index of the original physical table in the boot ensemble. -/
def position (k : Kind) : Nat := (origin k).elim WriteSourceRegistry.position WriteMixedControlTables.position

/-- The installed component, including write-source ports on memory refresh and ECALL. -/
def component (k : Kind) : Component SP1Field :=
  (origin k).elim WriteSourceRegistry.publisher WriteMixedControlTables.component

theorem position_lt (k : Kind) : position k < 86 := by rcases k with _|_|_|_|_|_|(_|_) <;> decide

private theorem registered (ctx : InstalledAssembly.Context) (k : Kind) :
    (Payload.assembly ctx).tables[position k]? = some (component k) := by
  let finish := ctx.rebasedHintQueue
  have bounds : 55 ≤ position k ∧ position k ≠ 63 ∧ position k < 86 := by
    rcases k with _|_|_|_|_|_|(_|_) <;> decide
  have original : (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target finish).tables[position k]? = some (component k) := by
    cases which : origin k with
    | inl src =>
      simpa only [position,component,which,Sum.elim_inl] using WriteSourceRegistry.publisher_at ctx.image ctx.source ctx.target finish src
    | inr control =>
      have unchanged : WriteSourceRegistry.sourceAt (position k) = none := by
        rcases k with _|_|_|_|_|_|(_|_) <;> first | rfl | cases which
      rw [WriteSourceRegistry.tables_eq,List.getElem?_mapIdx]
      simp only [position,component,which,Sum.elim_inr] at unchanged ⊢
      rw [WriteMixedControlTables.registered_at,Option.map_some]
      simp only [WriteSourceRegistry.decorate,unchanged,Option.elim_none]
  rw [Payload.retained_component ctx (by omega) (by omega) (by omega) bounds.2.1 _ original]
  have unchanged : Payload.atPosition (position k) = none := by rcases k with _|_|_|_|_|_|(_|_) <;> rfl
  simp only [Payload.decorate,unchanged,Option.elim_none]

/-- Reference the submitted table in the complete 130-table verifier. -/
@[expose] def slot (ctx : InstalledAssembly.Context) (k : Kind) : TableSlot (Payload.assembly ctx).tables (component k) :=
  TableSlot.ofGetElem? (registered ctx k)

theorem selected (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) (k : Kind) :
    BootProviderRows.remaining ctx w ((slot ctx k).table w).component.circuit.name = true := by
  let name := ((slot ctx k).table w).component.circuit.name
  change (BootReaderRows.remaining name && !([(hintNodeSlot ctx).table w,(hintSourceSlot ctx).table w,
    (hintSuffixSlot ctx).table w,(targetMemorySlot ctx false).table w,(targetMemorySlot ctx true).table w] : List (Table SP1Field)).any
      (fun t => t.component.circuit.name == name)) = true
  simp only [name,List.any_cons,List.any_nil]
  rw [(slot ctx k).table_component w,(hintNodeSlot ctx).table_component w,(hintSourceSlot ctx).table_component w,
    (hintSuffixSlot ctx).table_component w,(targetMemorySlot ctx false).table_component w,(targetMemorySlot ctx true).table_component w]
  rcases k with _|_|_|_|_|_|(_|_) <;> rfl

/-- Public physical heights include the generator's padding. Each HALT table has at most one row. -/
@[expose] def releaseHeight (limits : ResourceLimits) : Kind → Nat
  | .memoryBump => WitnessGeneration.demandHeight (3 * limits.events)
  | .stateBump | .ecall => WitnessGeneration.demandHeight limits.events
  | .haltPadding | .halt => 1
  | .noop | .hintLength _ => min (WitnessGeneration.demandHeight limits.events) (2^16)

private theorem native_control_cells {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (route : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (k : WriteMixedControlTables.Index) :
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono (InstalledAssembly.nativeBounds preset)
    ((SparseTape.nativeWitness execution preset).tables.map Table.table)[WriteMixedControlTables.position k]? =
      some (WriteMixedControlTables.table run route (.empty SP1Field) k).table := by
  intro run
  obtain ⟨_,_,rs,routed,ps,received,_,_,_,written,prepared,_⟩ := SparseTape.observedRows_correct execution preset
  cases Option.some.inj (routed.symm.trans route)
  rw [SparseTape.nativeWitness_eq_funded execution preset routed received written rfl prepared]
  exact funded_control_cells (ctx := ctx) execution (InstalledAssembly.nativeBounds preset)
    routed (.empty SP1Field) (.empty SP1Field) ps prepared k

/-- The compiler installs the original chronological row buffers of the refresh and host handlers. -/
theorem compiled_rows_fit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (Payload.assembly ctx)}
    (built : SparseTape.compileBoundary? ctx events = some w) (k : Kind) :
    ((slot ctx k).table w).length ≤ releaseHeight ctx.limits k := by
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    execution.1.mono (InstalledAssembly.nativeBounds preset)
  obtain ⟨mixed,route,ps,received,base,_,computed,cert⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty SP1Field) (.empty SP1Field)
  let keys := WriteProbe.SparseBoundary.registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events ps).isEmpty)
  let original := (origin k).elim (WriteMixedSourceTables.sourcesForKeys run route (.empty SP1Field) (.empty SP1Field) keys)
    (WriteMixedControlTables.table run route (.empty SP1Field))
  have bounds : 55 ≤ position k ∧ position k < 86 := by rcases k with _|_|_|_|_|_|(_|_) <;> decide
  have counted := computed rfl rfl
  have kept := compiled_counted_cells execution preset counted built (position k) (by omega) (Or.inr bounds.1)
  have atSlot : (w.tables.map Table.table)[position k]? = some original.table := by
    cases which : origin k with
    | inl source =>
      simpa only [position,original,which,Sum.elim_inl] using
        (kept.trans (by simpa only [position,which,Sum.elim_inl] using cert.placement.publisher_cells source))
    | inr control =>
      have unchanged : SnapshotClients.roleAt (position k) = none := by rcases k with _|_|_|_|_|_|(_|_) <;> decide
      have ordered := kept.trans (counted_cells execution preset counted _ (by omega))
      rw [SparseTape.orderedWitness_eq execution preset route received] at ordered
      have arrays := ordered.trans (OrderedGaps.retained_arrays ctx run.1 route (.empty SP1Field) (.empty SP1Field) ps _ _ (by omega) unchanged)
      simp only [position,original,which,Sum.elim_inr] at arrays ⊢
      exact arrays.trans (native_control_cells execution preset route control)
  have inside : position k < w.tables.length := by rw [← w.same_length,Payload.table_count]; omega
  rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at atSlot
  have height : ((slot ctx k).table w).length = original.length := congrArg List.length (Option.some.inj atSlot)
  rw [height]
  obtain ⟨inputs,emitted,_,memRows,stateRows,_,_⟩ := admissibleExecution_mixedBumpInventory run.1
  rw [routeBumpInputs?,route,Option.map_some] at emitted
  cases Option.some.inj emitted
  have eventsFit := execution.1.1.work.1
  have controls := ControlHandlers.tables_checked run.1 (.empty SP1Field)
  cases k with
  | memoryBump =>
    exact (InstalledAssembly.bumpTables_registerLength _ _ _ _ _).trans_le
      (WitnessGeneration.demandHeight_mono (memRows.trans (Nat.mul_le_mul_left 3 eventsFit)))
  | stateBump =>
    exact (WriteMixedControlTables.heights run route (.empty SP1Field)).1.trans_le
      (WitnessGeneration.demandHeight_mono (stateRows.trans eventsFit))
  | haltPadding =>
    apply (WriteMixedControlTables.heights run route (.empty SP1Field)).2.le.trans
    simp only [releaseHeight]
    split <;> decide
  | ecall =>
    obtain ⟨rows,done,count⟩ := admissibleExecution_routeMixedRows run.1
    cases Option.some.inj (done.symm.trans route)
    exact (MixedSyscallTable.table_length mixed (.empty SP1Field) (.empty SP1Field) (WriteMixedSourceTables.heights run route).ecall).trans_le
      (WitnessGeneration.demandHeight_mono ((List.length_filterMap_le ..).trans (count.le.trans eventsFit)))
  | halt => exact controls.2.2.2.2.2.1
  | noop =>
    refine Nat.le_min.mpr ⟨?_,controls.2.2.2.2.2.2.2⟩
    apply controls.2.2.2.2.2.2.1.trans_le
    apply WitnessGeneration.demandHeight_mono
    rw [ControlHandlers.noopRows,List.length_map]
    exact (List.length_filterMap_le ..).trans eventsFit
  | hintLength empty =>
    obtain ⟨rows,cap⟩ := (HintHandlers.tables_heights run.1 (.empty SP1Field)).2.2.1 empty
    refine Nat.le_min.mpr ⟨?_,cap⟩
    apply rows.trans_le
    apply WitnessGeneration.demandHeight_mono
    have bound := (List.length_filterMap_le .. : (HintHandlers.history ctx.image ctx.source events).length ≤ (List.finRange events.length).length)
    rw [List.length_finRange] at bound
    exact (List.length_filterMap_le ..).trans (bound.trans eventsFit)

/-- The private opening returned by the boot compiler fits the same public capacities. -/
theorem compiled_opening_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (k : Kind) :
    ((slot (context c w.hints w.native.target) k).table w.rows).length ≤ releaseHeight c.limits k :=
  compiled_rows_fit (w.native.execution_of_check (compileOpened?_accepted built).2).1 preset (compileOpened?_rows built) k

end SP1Clean.Export.BootControlRows
