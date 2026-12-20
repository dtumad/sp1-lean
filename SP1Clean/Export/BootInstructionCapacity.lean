module

public import SP1Clean.Export.BootInstructionRows
import SP1Clean.Export.BootSnapshotCapacity
import ToClean.Air.DemandHeightInterval

/-! # The release compiler's ordinary instruction row budget

Each physical instruction bucket contains the events routed to that family and the
native power-of-two padding. Resource and payload installations preserve these cells,
so the release statement's event limit bounds every family before private input arrives.
-/

public section

open Clean

namespace SP1Clean.Export.BootInstructionRows
open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen BootExecution
open NativeShard NativeShard.SpatialReads
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

/-- The executable compiler's installed rows fit the rounded event budget at every ordinary slot. -/
theorem compiled_rows_fit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (Payload.assembly ctx)}
    (built : SparseTape.compileBoundary? ctx events = some w) (id : InstructionChipId) :
    ((slot ctx id).table w).length ≤ WitnessGeneration.demandHeight ctx.limits.events := by
  let i := WriteSourceRegistry.position (.ordinary id)
  have small : InstructionChipId.all.idxOf id < 25 := List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)
  have bounds : 7 ≤ i ∧ i < 32 := by change 7 ≤ 7 + _ ∧ 7 + _ < 32; omega
  obtain ⟨mixed,route,_,_,base,_,computed,cert⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty SP1Field) (.empty SP1Field)
  have exactCells := (compiled_counted_cells execution preset (computed rfl rfl) built i
    (by omega) (Or.inl bounds.2)).trans (cert.placement.publisher_cells (.ordinary id))
  have inside : i < w.tables.length := by rw [← w.same_length,Payload.table_count]; omega
  rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at exactCells
  have height := congrArg List.length (Option.some.inj exactCells)
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    execution.1.mono (InstalledAssembly.nativeBounds preset)
  change ((slot ctx id).table w).length = (InstalledInstructionTables.table id (WriteMixedSourceTables.bucket mixed id)
    (.empty SP1Field) (.empty SP1Field) ((WriteMixedSourceTables.heights run route).ordinary id)).length at height
  rw [height,InstalledInstructionTables.table_length]
  apply WitnessGeneration.demandHeight_mono
  obtain ⟨rows,same,count⟩ := admissibleExecution_routeMixedRows execution.1.1
  obtain rfl := Option.some.inj (same.symm.trans route)
  exact (EventBuckets.length_le _ id).trans ((List.length_filterMap_le ..).trans (count.le.trans execution.1.1.work.1))

/-- The same public bound holds on the exact opening returned by the public boot compiler. -/
theorem compiled_opening_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (id : InstructionChipId) :
    ((slot (context c w.hints w.native.target) id).table w.rows).length ≤ WitnessGeneration.demandHeight c.limits.events := by
  have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
  exact compiled_rows_fit execution preset (compileOpened?_rows built) id

end SP1Clean.Export.BootInstructionRows
