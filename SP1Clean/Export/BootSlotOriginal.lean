/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootSlotBounds
import ToClean.Air.DemandHeightInterval

/-! # Memory boundaries and host tables in the boot allocation

The boot compiler preserves the physical rows of the ordered memory witness.
Both initial and final rows use the same distinct-key height as the outgoing check.
Each commitment lane has its own padded subsequence of the retired events.
-/

public section

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
  {output : EnsembleWitness (Payload.assembly ctx)} (made : SparseTape.compileBoundary? ctx events = some output)

include made in
private theorem originalCells (i : Nat) (early : i < 98) (outside : i < 32 ∨ 55 ≤ i) :
    (output.tables.map Table.table)[i]? =
      ((SparseTape.orderedWitness execution preset).tables.map Table.table)[i]? := by
  obtain ⟨_,_,_,_,_,_,computed,_⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty SP1Field) (.empty SP1Field)
  exact (compiled_counted_cells execution preset (computed rfl rfl) made i (by omega) outside).trans
    (counted_cells execution preset (computed rfl rfl) i early)

include made in
private theorem originalHeight (i : Nat) (early : i < 98) (outside : i < 32 ∨ 55 ≤ i) :
    output.heights[i]? = (SparseTape.orderedWitness execution preset).heights[i]? := by
  have same := congrArg (Option.map List.length) (originalCells execution preset made i early outside)
  simpa only [EnsembleWitness.heights,List.getElem?_map,Option.map_map,Function.comp_def,Table.length] using same

include execution preset made in
private theorem boundaryHeight (ram closing : Bool) :
    output.heights[(if closing then 3 else 0) + (if ram then 1 else 0)]? =
      output.heights[WriteMixedFixedResources.position (.check ram)]? := by
  obtain ⟨_,_,_,route,packets,read,_⟩ := SparseTape.observedRows_correct execution preset
  rw [originalHeight execution preset made _ (by cases closing <;> cases ram <;> decide) (Or.inl (by cases closing <;> cases ram <;> decide)),
    originalHeight execution preset made _ (by cases ram <;> decide) (Or.inr (by cases ram <;> decide)),
    SparseTape.orderedWitness_eq execution preset route read]
  let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
  have same := OrderedGaps.boundary_heights ctx run route (.empty SP1Field) (.empty SP1Field) packets (SparseTape.nativeWitness execution preset) ram
  dsimp only at same
  cases closing <;> cases ram
  · exact same.1.trans same.2.2.symm
  · exact same.1.trans same.2.2.symm
  · exact same.2.1.trans same.2.2.symm
  · exact same.2.1.trans same.2.2.symm

/-- Registers use at most 32 entries. RAM uses at most one new cell per event plus host writes. -/
@[expose] def reader (ram : Bool) : Rule where
  position := WriteMixedFixedResources.position (.check ram)
  height c := targetReaderCapacity c.limits ram
  covers := fun preset built => ofSlot (targetCheckSlot _ ram) rfl (compiled_opening_reader_fits preset built ram)

/-- Slots 0, 1, 3 and 4 reuse the two corresponding outgoing reader budgets. -/
@[expose] def boundary (ram closing : Bool) : Rule where
  position := (if closing then 3 else 0) + (if ram then 1 else 0)
  height := (reader ram).height
  covers := by
    intro c hs w preset built h actual
    have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    exact (reader ram).covers preset built h
      ((boundaryHeight execution preset (compileOpened?_rows built) ram closing).symm.trans actual)

private theorem terminalHeight (closing : Bool) :
    (SparseTape.orderedWitness execution preset).heights[if closing then 5 else 2]? = some 1 := by
  unfold SparseTape.orderedWitness SparseTape.OrderedInputs.install
  rw [OrderedGaps.install_heights]
  cases closing <;> rfl

/-- One terminal each for the initial and final ordered Memory scans. -/
@[expose] def terminal (closing : Bool) : Rule where
  position := if closing then 5 else 2
  height _ := 1
  covers := by
    intro c hs w preset built h actual
    have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    have bound := originalHeight execution preset (compileOpened?_rows built) (if closing then 5 else 2)
      (by split <;> decide) (Or.inl (by split <;> decide))
    exact (Option.some.inj (actual.symm.trans (bound.trans (terminalHeight execution preset closing)))).le

open WriteMixedHostTables in
private theorem hostCells (k : Index) :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    ((SparseTape.nativeWitness execution preset).tables.map Table.table)[position k]? = some (table run (.empty SP1Field) k).table := by
  intro run
  obtain ⟨_,_,_,routed,_,received,_,_,_,written,prepared,_⟩ := SparseTape.observedRows_correct execution preset
  rw [SparseTape.nativeWitness_eq_funded execution preset routed received written rfl prepared]
  exact funded_host_cells (ctx := ctx) execution (InstalledAssembly.nativeBounds preset)
    routed (.empty SP1Field) (.empty SP1Field) _ prepared k

open WriteMixedHostTables in
include made in
private theorem installedHost (k : Index) :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    (output.tables.map Table.table)[position k]? = some (table run (.empty SP1Field) k).table := by
  intro run
  have role : 55 ≤ position k ∧ position k < 98 ∧ SnapshotClients.roleAt (position k) = none := by
    cases k with
    | observation i => fin_cases i <;> decide
    | bank d lane => cases lane with
      | none => cases d <;> decide
      | some i => cases d <;> fin_cases i <;> decide
  obtain ⟨_,_,_,route,ps,read,_⟩ := SparseTape.observedRows_correct execution preset
  have prior := originalCells execution preset made (position k) role.2.1 (Or.inr role.1)
  rw [SparseTape.orderedWitness_eq execution preset route read] at prior
  have kept := OrderedGaps.retained_arrays ctx run route (.empty SP1Field) (.empty SP1Field) ps (SparseTape.nativeWitness execution preset) _ (by omega) role.2.2
  exact prior.trans (kept.trans (hostCells execution preset k))

open WriteMixedHostTables in
/-- The terminal tables issue one row at most. Every other lane is padded independently. -/
@[expose] def host (k : Index) : Rule where
  position := position k
  height c := match k with
    | .bank _ (some _) | .observation 0 => demandHeight c.limits.events
    | _ => 1
  covers := by
    intro c hs w preset built
    have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    have within := execution.1.1.work.1
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    apply ofCells (installedHost execution preset (compileOpened?_rows built) k)
    cases k with
    | bank d lane =>
      cases lane with
      | none => exact le_refl 1
      | some i =>
        refine (lane_height run (.empty SP1Field) d i).trans_le (demandHeight_mono ?_)
        have count := (CommitBanks.rows_origins (bankRows_eq run d)).length_eq
        exact (List.length_filterMap_le ..).trans (count.le.trans ((List.length_filterMap_le ..).trans within))
    | observation i =>
      have one (mode : SP1Clean.OrdinaryObservation.Mode) (input : Option (SP1Clean.OrdinaryObservation.TerminalInputs SP1Field)) :
          (observationTerminalTable mode input (.empty SP1Field)).length ≤ 1 := by
        cases input
        · exact Nat.zero_le _
        · exact le_rfl
      fin_cases i
      · exact (observation_height run (.empty SP1Field)).trans_le (demandHeight_mono ((List.countP_le_length ..).trans within))
      all_goals exact one _ _

include execution preset made in
private theorem bytePermissionHeight :
    ∃ n, output.heights[61]? = some n ∧ n ≤ demandHeight (8 * ctx.limits.events + ctx.limits.writeBytes) := by
  obtain ⟨_,_,mixed,route,packets,read,_,_,_,written,prepared,_⟩ := SparseTape.observedRows_correct execution preset
  let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
  let guard := MixedPermissionDemand.guardTable run route (.empty SP1Field)
  have guardCells : ((SparseTape.nativeWitness execution preset).tables.map Table.table)[61]? = some guard.table := by
    rw [SparseTape.nativeWitness_eq_funded execution preset route read written rfl prepared]
    unfold fundedWitness
    apply assembled_original_cells
    unfold supervisorFromReads WriteGeneratedByteClients.supervisor
    apply WriteMixedFixedResources.original_arrays (id := .permission false)
  have prior := originalCells execution preset made 61 (by decide) (Or.inr (by decide))
  rw [SparseTape.orderedWitness_eq execution preset route read] at prior
  have kept := OrderedGaps.retained_arrays ctx run route (.empty SP1Field) (.empty SP1Field) packets
    (SparseTape.nativeWitness execution preset) 61 (by decide) (by decide)
  refine ⟨guard.length,?_,?_⟩
  · have same := congrArg (Option.map List.length) (prior.trans (kept.trans guardCells))
    simpa only [EnsembleWitness.heights,List.getElem?_map,Option.map_map,Option.map_some,Function.comp_def,Table.length] using same
  · unfold guard MixedPermissionDemand.guardTable PermissionTables.table
    unfold Table.length
    erw [Table.ofInputs_length,guardedRows_length,PermissionTables.inputs,List.length_map]
    exact demandHeight_mono (MixedPermissionDemand.byte_count execution.1.1 route)

/-- The permission guard checks up to eight bytes per store and every guest hint byte. -/
@[expose] def bytePermissions : Rule where
  position := 61
  height c := demandHeight (8 * c.limits.events + c.limits.writeBytes)
  covers := by
    intro c hs w preset built h actual
    have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨_,eqn,small⟩ := bytePermissionHeight execution preset (compileOpened?_rows built)
    exact (Option.some.inj (actual.symm.trans eqn)).trans_le small

end SP1Clean.Export.BootExecution.SlotCapacity
