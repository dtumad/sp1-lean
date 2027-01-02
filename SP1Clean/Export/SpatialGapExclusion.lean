module

public import SP1Clean.Export.SpatialGapSources
public import SP1Clean.Export.SpatialReplayInputs
import SP1Clean.Export.WriteQuietReplay
import SP1Clean.Soundness.OrderedMemoryGapErasure
import SP1Clean.Soundness.OrderedMemoryGaps

/-! # Quiet gaps in the source frontier of the recovered CPU execution

The original core uses the same source tables after erasing their appended count
cells. Its strict ordered walk therefore excludes every source record from a
matched quiet opening.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteProbe SnapshotMemoryEnsemble
private abbrev ids := OrderedGaps.sourceIds

private theorem active_edge_transport (s : MemorySnapshot) (wide narrow : List (Table SP1Field))
    (nsize : 3 ≤ narrow.length)
    (arrays : ∀ i : Fin 3, (narrow.map Table.table)[i.val]? =
      ((wide.map Table.table)[i.val]?).map (List.map (fun row => row.extract 0 (viewFor (p := SP1Prime) s ids[i.val]).component.width)))
    (selected : TableId × Environment SP1Field)
    (present : selected ∈ TransitionView.readIndexedActiveRows ids (viewFor s) (wide.take 3)) :
    ∃ target ∈ TransitionView.readIndexedActiveRows ids (viewFor s) (narrow.take 3),
      (viewFor s target.1).edge target.2 = (viewFor s selected.1).edge selected.2 := by
  obtain ⟨physical,active⟩ := TransitionView.mem_readIndexedActiveRows.mp present
  obtain ⟨⟨id,t⟩,paired,occurs⟩ := List.mem_flatMap.mp physical
  obtain ⟨row,used,rfl⟩ := List.mem_map.mp occurs
  obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp paired
  have bounds := hi
  simp only [List.length_zip,List.length_take,show ids.length = 3 from rfl,lt_min_iff] at bounds
  have small : i < 3 := bounds.1
  have hw : i < wide.length := bounds.2.2
  have hn : i < narrow.length := by omega
  rw [List.getElem_zip,List.getElem_take] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  let view := viewFor (p := SP1Prime) s ids[i]
  let cells := row.extract 0 view.component.width
  have raw := arrays ⟨i,small⟩
  simp only [List.getElem?_map,List.getElem?_eq_getElem hw,List.getElem?_eq_getElem hn,Option.map_some,Option.some.injEq] at raw
  have copied : cells ∈ narrow[i].table := raw ▸ List.mem_map_of_mem used
  have transport := OrderedMemoryGapProviders.eraseCount_edge s ids[i] row wide[i].data narrow[i].data
  let target := (ids[i], narrow[i].environment cells)
  refine ⟨target,TransitionView.mem_readIndexedActiveRows.mpr ⟨?_, transport.1.trans active⟩,transport.2⟩
  apply List.mem_flatMap.mpr
  refine ⟨(ids[i],narrow[i]),?_,List.mem_map.mpr ⟨cells,copied,rfl⟩⟩
  apply List.mem_iff_getElem.mpr
  refine ⟨i,by simp only [List.length_zip,List.length_take,show ids.length = 3 from rfl,lt_min_iff]; exact ⟨small,small,hn⟩,?_⟩
  rw [List.getElem_zip,List.getElem_take]

open WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)
private abbrev projectedObserver (w : EnsembleWitness (withCumulativeResources ctx)) :=
  projectObserver (declarationsOf (projectNative ctx w))

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly
  WriteObservationAssembly.assembly

private theorem core_source_arrays (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 3) :
    ((cpuCore (projectedObserver ctx w)).tables.map Table.table)[i.val]? =
      (((projectOrdered ctx w).tables.map Table.table)[i.val]?).map (List.map
        (fun row => row.extract 0 (viewFor (p := SP1Prime) ctx.source.sail.memorySnapshot ids[i.val]).component.width)) := by
  let core := cpuCore (projectedObserver ctx w)
  let native := projectNative ctx w
  have enough : i.val < core.tables.length := by
    rw [← core.same_length]
    change i.val < (LocalCore.tables (p := SP1Prime) ctx.image ctx.source).length
    rw [LocalCore.tables_length]
    omega
  have shift : i.val < native.tables.length := by rw [← native.same_length, NativeShard.table_count]; omega
  have rows := NativeShard.core_rows_before_halt native ⟨i.val,by omega⟩ enough shift
  have same : (core.tables.map Table.table)[i.val]? = (native.tables.map Table.table)[i.val]? := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem enough,List.getElem?_eq_getElem shift,Option.map_some]
    exact congrArg some rows
  exact same.trans (OrderedGaps.erase_source_rows ctx (projectOrdered ctx w) i)

/-- Both rank endpoints of a physical opening occur together on one active row of
the recovered CPU's actual incoming-register, RAM and terminal inventory. -/
theorem opening_matches_core (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1) :
    let original := LocalCore.sourceWitness (cpuCore (projectObserver (declarationsOf (projectNative ctx w))))
    let r := (openingInput row).1.1
    let rows := (SnapshotMemoryEnsemble.inventory (p := SP1Prime) ctx.source.sail.memorySnapshot).indexedRows original
    ∃ target : TableId × Environment SP1Field, target ∈ rows ∧
      (viewFor ctx.source.sail.memorySnapshot target.1).edge target.2 = (r.previous,r.current) := by
  intro original r rows
  let s := ctx.source.sail.memorySnapshot
  let core := cpuCore (projectedObserver ctx w)
  have size : 3 ≤ core.tables.length := by
    rw [← core.same_length]
    exact (LocalCore.tables_length (p := SP1Prime) ctx.image ctx.source).symm ▸ (by decide : 3 ≤ 61)
  obtain ⟨selected,present,edge⟩ := opening_matches_source ctx w checked fit balance row found active
  obtain ⟨actual,member,same⟩ := active_edge_transport s (projectOrdered ctx w).tables core.tables size
    (core_source_arrays ctx w) selected present
  refine ⟨actual,?_,same.trans edge⟩
  change actual ∈ TransitionView.readIndexedActiveRows _ _ _
  exact member

private theorem source_order (w : EnsembleWitness (withCumulativeResources ctx))
    (replay : ReplayInputs (projectedObserver ctx w)) :
    (LocalCore.sourceWitness (cpuCore (projectedObserver ctx w))).BalancedChannel
      (OrderedBoundary.channel SnapshotMemoryEnsemble.channelName).toRaw := by
  let obs := projectedObserver ctx w
  let old := supervisor (observed obs)
  let ch := (OrderedBoundary.channel (p := SP1Prime) SnapshotMemoryEnsemble.channelName).toRaw
  have registered : ch ∈ (LocalCore.baseEnsemble ctx.image ctx.source).channels :=
    by simp [ch,LocalCore.baseEnsemble]
  have localLedger := HostLocalCore.localWitness_other (WriteSourceRegistry.hostWitness old) ch registered
    (by apply ne_of_apply_ne RawChannel.name; decide) (by apply ne_of_apply_ne RawChannel.name; decide)
    (HostHintReadLocal.source_boundary_silent ctx.source ch (List.mem_cons_self ..))
  change BalancedInteractions ((LocalCore.sourceWitness (cpuCore obs)).interactionsWith ch)
  rw [LocalCore.sourceWitness_interactions]
  change BalancedInteractions ((HostLocalCore.localWitness (WriteSourceRegistry.hostWitness old)).interactionsWith ch)
  rw [localLedger,WriteSourceRegistry.host_core_ledger old ch registered]
  exact replay.boundaries _ (List.mem_cons_self ..)

/-- No touched source location in the authenticated CPU frontier lies strictly inside
the rank pair opened by an active physical row. -/
theorem opening_excludes_record (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1) :
    let obs := projectObserver (declarationsOf (projectNative ctx w))
    let r := (openingInput row).1.1
    ∀ record ∈ (SnapshotMemoryEnsemble.inventory (p := SP1Prime) ctx.source.sail.memorySnapshot).records
        (LocalCore.sourceWitness (cpuCore obs)),
      (MemoryMsg.locOf record).busAddress + 1 ≤ r.previous.toNat ∨ r.current.toNat ≤ (MemoryMsg.locOf record).busAddress + 1 := by
  intro obs r record used
  let old := supervisor (observed obs)
  have replay := replay_inputs ctx w checked fit balance
  have membership (ch : RawChannel SP1Field) (present : ch ∈ SnapshotMemoryEnsemble.membershipChannels ctx.source.sail.memorySnapshot) :
      (cpuCore obs).BalancedChannel ch := by
    change BalancedInteractions ((cpuCore obs).interactionsWith ch)
    rw [show (cpuCore obs).interactionsWith ch = old.interactionsWith ch from
      WriteSourceRegistry.core_membership_ledger old ch present]
    exact replay.boundaries ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ present))
  obtain ⟨selected,present,same⟩ := opening_matches_core ctx w checked fit balance row found active
  have exclusion := (SnapshotMemoryEnsemble.inventory (p := SP1Prime) ctx.source.sail.memorySnapshot).gap_excludes_record
    (LocalCore.sourceWitness (cpuCore obs)) (LocalCore.afterSourceTables_silent ctx.image ctx.source)
    (LocalCore.sourceTables_spec_of_channels (cpuCore obs) replay.coreChecked replay.cpu.byte membership)
    (source_order ctx w replay) selected present record used
  change (MemoryMsg.locOf record).busAddress + 1 ≤ ((viewFor ctx.source.sail.memorySnapshot selected.1).edge selected.2).1.toNat ∨
    ((viewFor ctx.source.sail.memorySnapshot selected.1).edge selected.2).2.toNat ≤ (MemoryMsg.locOf record).busAddress + 1 at exclusion
  rw [same] at exclusion
  exact exclusion

/-- The version published by an active quiet opening serves its reads from the same
realized memory history as the chronological CPU and host words. -/
theorem opening_serves_replay (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1)
    {paths : MemoryPaths} (replay : RealizedMemoryReplay (projectObserver (declarationsOf (projectNative ctx w))) paths) :
    (openingInput row).1.1.version.Serves (paths.Reads ctx.source) := by
  obtain ⟨fixed,clipped⟩ := opening_source_spec w checked fit balance row found active
  exact replay.quiet_version clipped "sp1.native.write_source_words" fixed
    (opening_excludes_record ctx w checked fit balance row found active)

/-- Raw acceptance supplies one physical witness and one realized Memory history that
serves every nonzero version publication from the quiet-opening table on that witness. -/
theorem quiet_reads_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ (w : EnsembleWitness (withCumulativeResources ctx)) (paths : MemoryPaths),
      w.publicInput = header ∧ w.heights = heights ∧ w.Constraints ∧
      w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧
      RealizedMemoryReplay (projectObserver (declarationsOf (projectNative ctx w))) paths ∧
      ∀ i ∈ ((openingSlot ctx).table w).interactionsWith versionChannel.toRaw, i.mult ≠ 0 →
        ∃ row ∈ ((openingSlot ctx).table w).table, (openingInput row).2 = 1 ∧
          i = versionChannel.pushedIfValue (openingInput row).1.2 (openingInput row).1.1.version ∧
          (openingInput row).1.1.version.Serves (paths.Reads ctx.source) := by
  obtain ⟨w,headerEq,heightsEq,checked,fit,balanced,inputs⟩ := replay_inputs_of_statement ctx accepted
  obtain ⟨paths,replay⟩ := inputs.realized_memory
  refine ⟨w,paths,headerEq,heightsEq,checked,fit,balanced,replay,?_⟩
  intro i member live
  obtain ⟨row,found,active,emitted⟩ := opening_version_origin w checked i member live
  exact ⟨row,found,active,emitted,opening_serves_replay ctx w checked fit balanced row found active replay⟩

end SP1Clean.Export.NativeShard.SpatialReads
