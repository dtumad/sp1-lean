/-
Authors: Devon Tuma
-/
import SP1Clean.Export.BootSlotFixed
import SP1Clean.Export.WriteBlockPreset
import SP1Clean.Export.WriteStreamCapacity
import SP1Clean.Export.HintSnapshotCapacity

/-! # WRITE preprocessing and resource terminals for the public boot budget

The fixed transcript includes destination output and consumed source replies.
The independently padded inventories for stream blocks, aligned memory words,
and the outgoing hint walk have separate ceilings.
-/

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly SpatialReads.assembly OrderedGaps.assembly


variable (ctx : InstalledAssembly.Context)

private theorem observerAt (i : Nat) (inside : i < 19) (other : i ≠ 8 ∧ i ≠ 11 ∧ i ≠ 16)
    (silent : Payload.atPosition (98 + i) = none) :
    (Payload.assembly ctx).tables[98 + i]? = (WriteObservationAssembly.tables ctx.source ctx.target)[i]? := by
  rw [spatialAt ctx (by omega) silent (by omega),retained_at ctx (by omega) (by omega)]
  let last := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let src := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target last
  have size : src.tables.length = 98 := by
    rw [show src.tables = _ from WriteSourceRegistry.tables_eq ..,List.length_mapIdx,WriteSourceRegistry.base_length]
  rw [original_components]
  change ((src.tables ++ WriteObservationAssembly.tables ctx.source ctx.target) ++ [_])[98 + i]? = _
  rw [List.getElem?_append_left (by rw [List.length_append,size]; change 98 + i < 98 + 19; omega),
    List.getElem?_append_right (by omega),size]
  simp

/-- The original allocation check in the complete physical registry. -/
theorem sealAt : (Payload.assembly ctx).tables[109]? = some (HostResources.allocationSeal ctx) := by
  rw [priorAt ctx (by decide) rfl]
  change ((((HostResources.assembly ctx).tables.set 109 _).set 114 _ ++ _)[109]?) = _
  rw [List.getElem?_append_left (by rw [List.length_set,List.length_set,HostResources.table_count]; decide),
    List.getElem?_set_ne (by decide),List.getElem?_set_self (by rw [HostResources.table_count]; decide)]

private theorem declarationsAt : (Payload.assembly ctx).tables[117]? = some (CommitmentDeclaration.source ctx.commitments) := by
  rw [spatialAt ctx (by decide) rfl (by decide),retained_at ctx (by decide) (by decide),NativeShard.tables_eq]
  have size : (observer ctx).tables.length = 117 := WriteObservationAssembly.table_count ..
  rw [List.getElem?_append_right (by omega),size]
  rfl

private theorem quietAt (j : Fin 2) :
    (Payload.assembly ctx).tables[118 + j.val]? = (SpatialReads.extra ctx)[j.val]? := by
  have absent : Payload.atPosition (118 + j.val) = none := by fin_cases j <;> rfl
  rw [spatialAt ctx (by omega) absent (by omega),(SpatialReads.appended ctx).tables,
    List.getElem?_append_right (by rw [OrderedGaps.table_count]; omega),OrderedGaps.table_count,Nat.add_sub_cancel_left]

private theorem countedAt : (Payload.assembly ctx).tables[120]? =
    some (WeightedCounter.component (ProgramCounterInstallation.name (SpatialReads.assembly ctx)) ctx.limits.events) := by
  rw [priorAt ctx (by decide) rfl]
  change ((((HostResources.assembly ctx).tables.set 109 _).set 114 _ ++ _)[120]?) = _
  rw [List.getElem?_append_left (by rw [List.length_set,List.length_set,HostResources.table_count]; decide),
    List.getElem?_set_ne (by decide),List.getElem?_set_ne (by decide)]
  change (((((HostResources.base ctx).tables.set 106 _) ++ _).set 63 _)[120]?) = _
  rw [List.getElem?_set_ne (by decide),List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; decide),
    List.getElem?_set_ne (by decide)]
  change (((SpatialReads.assembly ctx).tables.set 6 _ ++ _)[120]?) = _
  rw [List.getElem?_append_right (by rw [List.length_set,SpatialReads.table_count]),List.length_set,SpatialReads.table_count]
  rfl

private theorem totalsAt : (Payload.assembly ctx).tables[122]? =
    some (CumulativeBudget.terminalComponent (HostResources.names ctx) (HostResources.limits ctx) (by decide)) := by
  rw [priorAt ctx (by decide) rfl]
  change ((((HostResources.assembly ctx).tables.set 109 _).set 114 _ ++ _)[122]?) = _
  rw [List.getElem?_append_left (by rw [List.length_set,List.length_set,HostResources.table_count]; decide),
    List.getElem?_set_ne (by decide),List.getElem?_set_ne (by decide)]
  change (((((HostResources.base ctx).tables.set 106 _) ++ _).set 63 _)[122]?) = _
  rw [List.getElem?_set_ne (by decide),List.getElem?_append_right (by rw [List.length_set,withEventCounter_count]; decide),
    List.length_set,withEventCounter_count]
  rfl

/-- Fixed row position of the WRITE metadata provider. -/
theorem streamAt : (Payload.assembly ctx).tables[105]? =
    some (WriteEffects.streamComponent ctx.source.host ctx.target.host) :=
  (observerAt ctx 7 (by decide) (by decide) rfl).trans rfl

/-- Stream metadata for every admitted pair of endpoints. -/
def stream : Rule where
  position := 105
  height _ := 2^30
  covers := by
    intro c hs w preset built
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1.1.1
    apply ofFixed (component := WriteEffects.streamComponent ctx.source.host ctx.target.host)
      (streamAt ctx)
    intro rows fixed
    exact fixed.1.trans_le (InstalledAssembly.fixedProviderPreset_stream_height ctx run preset)

/-- Physical slot of the outgoing word walk, including native queue links. -/
theorem outgoingAt : (Payload.assembly ctx).tables[108]? =
    some (HostHintSnapshot.component ctx.target.host.io.hints) :=
  (observerAt ctx 10 (by decide) (by decide) rfl).trans rfl

/-- The outgoing queue inventory is charged against the endpoint byte ceiling. -/
def outgoing : Rule where
  position := 108
  height _ := 2^26
  covers := by
    intro c hs w preset built
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1.1.1
    apply ofFixed (component := HostHintSnapshot.component ctx.target.host.io.hints)
      (outgoingAt ctx)
    intro rows fixed
    exact fixed.1.trans_le (InstalledAssembly.fixedProviderPreset_hint_snapshot_height ctx run preset)

/-- Allocation seal for the authenticated outgoing queue root. -/
def queueSeal : Rule where
  position := 109
  height _ := 1
  covers := by
    intro c hs w _ _
    apply ofFixed (sealAt _)
    intro rows fixed
    exact fixed.1.le

/-- Registered position of the packed stream block provider. -/
theorem blocksAt : (Payload.assembly ctx).tables[110]? =
    some (WriteEffects.blockComponent ctx.source.host ctx.target.host) :=
  (observerAt ctx 12 (by decide) (by decide) rfl).trans rfl

/-- Eight-byte blocks of the fixed transcript, including independent padding. -/
def blocks : Rule where
  position := 110
  height _ := 2^27
  covers := by
    intro c hs w preset built
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1.1.1
    apply ofFixed (component := WriteEffects.blockComponent ctx.source.host ctx.target.host)
      (blocksAt ctx)
    intro rows fixed
    exact fixed.1.trans_le (InstalledAssembly.fixedProviderPreset_block_height (ctx := ctx) run preset)

/-- The static table of every alignment plan. -/
def plan : Rule where
  position := 111
  height _ := 512
  covers := by
    intro c hs w _ _
    let ctx := context c w.hints w.native.target
    apply ofFixed (component := WriteEffects.planComponent)
      ((observerAt ctx 13 (by decide) (by decide) rfl).trans rfl)
    intro rows fixed
    exact fixed.1.trans_le (WriteEffects.planTable_height (p := SP1Prime)).le

/-- The cursor terminal, after all observer decorations. -/
theorem closeAt : (Payload.assembly ctx).tables[112]? =
    some (WriteEffects.closeComponent ctx.source ctx.target) :=
  (observerAt ctx 14 (by decide) (by decide) rfl).trans rfl

/-- Stream termination is one complete four-cursor row. -/
def close : Rule where
  position := 112
  height _ := 1
  covers := by
    intro c hs w _ _
    let ctx := context c w.hints w.native.target
    apply ofFixed (component := WriteEffects.closeComponent ctx.source ctx.target)
      (closeAt ctx)
    intro rows fixed
    exact fixed.1.le

/-- Two banks of eight commitment words. -/
def declarations : Rule where
  position := 117
  height _ := 16
  covers := by
    intro c hs w _ _
    apply ofFixed (declarationsAt _)
    intro rows fixed
    refine fixed.1.trans_le ?_
    change (CommitmentDeclaration.table (p := SP1Prime) c.commitments).height ≤ 16
    simp only [StaticTable.height,CommitmentDeclaration.table,StaticTable.ofRows,CommitmentDeclaration.rows,
      List.length_append,List.length_ofFn]
    decide

/-- The public memory image determines the fixed word partition. -/
def quiet : Rule where
  position := 119
  height c := (WriteProbe.QuietOpening.source (p := SP1Prime) c.image.memorySnapshot.memory).height
  covers := by
    intro c hs w _ _
    let ctx := context c w.hints w.native.target
    apply ofFixed (component := (WriteProbe.QuietOpening.source ctx.source.sail.memory).component
      (WordIntervalReads.index_bound ctx.source.sail.memory _)) ((quietAt ctx 1).trans rfl)
    intro rows fixed
    exact fixed.1.le

/-- The program event accumulator has one terminal. -/
def eventCounter : Rule where
  position := 120
  height _ := 1
  covers := by
    intro c hs w _ _
    apply ofFixed (countedAt _)
    intro rows fixed
    exact fixed.1.le

/-- The read and write counters each have one terminal. -/
def totals : Rule where
  position := 122
  height _ := 2
  covers := by
    intro c hs w _ _
    apply ofFixed (totalsAt _)
    intro rows fixed
    exact fixed.1.le

end SP1Clean.Export.BootExecution.SlotCapacity
