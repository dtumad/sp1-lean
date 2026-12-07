import SP1Clean.Export.BootInstructionRows
import SP1Clean.Export.BootSnapshotCapacity

/-! # The release compiler's ordinary instruction row budget

Each physical instruction bucket contains the events routed to that family and the
native power-of-two padding. Resource and payload installations preserve these cells,
so the release statement's event limit bounds every family before private input arrives.
-/

namespace SP1Clean.Export.BootInstructionRows
open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen BootExecution
open NativeShard NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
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
  unfold SparseTape.compileBoundary? at built
  obtain ⟨prior,made,added⟩ := Option.bind_eq_some_iff.mp built
  let input := Payload.scheduledInputs ctx prior
  change (if fit : input.Fits then some (Payload.extendWitness ctx prior input fit) else none) = some w at added
  split at added
  next fits =>
    cases Option.some.inj added
    let out := Payload.extendWitness ctx prior input fits
    have finalCells : (out.tables.map Table.table)[i]? = (prior.tables.map Table.table)[i]? := by
      unfold out Payload.extendWitness
      rw [Ensemble.AppendedTables.extend_arrays,Ensemble.SameRows.arrays,List.getElem?_append_left]
      rw [List.length_map,← prior.same_length,HintPeaks.table_count]
      omega
    obtain ⟨mixed,route,_,_,base,_,computed,cert⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty Fp) (.empty Fp)
    have exactCells := (finalCells.trans (Payload.compiled_publisher_cells execution preset (computed rfl rfl) made i
      (by omega) (Or.inl bounds.2))).trans (cert.placement.publisher_cells (.ordinary id))
    have inside : i < out.tables.length := by rw [← out.same_length,Payload.table_count]; omega
    rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at exactCells
    have height := congrArg List.length (Option.some.inj exactCells)
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native), execution.1.2⟩
    change ((slot ctx id).table out).length = (InstalledInstructionTables.table id (WriteMixedSourceTables.bucket mixed id)
      (.empty Fp) (.empty Fp) ((WriteMixedSourceTables.heights run route).ordinary id)).length at height
    rw [height,InstalledInstructionTables.table_length]
    apply WitnessGeneration.demandHeight_mono
    obtain ⟨rows,same,count⟩ := admissibleExecution_routeMixedRows execution.1.1
    obtain rfl := Option.some.inj (same.symm.trans route)
    exact (EventBuckets.length_le _ id).trans ((List.length_filterMap_le ..).trans (count.le.trans execution.1.1.work.1))
  next => contradiction

/-- The same public bound holds on the exact opening returned by the public boot compiler. -/
theorem compiled_opening_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (id : InstructionChipId) :
    ((slot (context c w.hints w.native.target) id).table w.rows).length ≤ WitnessGeneration.demandHeight c.limits.events := by
  have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
  unfold compileOpened? at built
  split at built
  next => contradiction
  next =>
    split at built
    next =>
      obtain ⟨rows,made,rfl⟩ := Option.map_eq_some_iff.mp built
      unfold Payload.checkedCompiler at made
      obtain ⟨_,generated,test⟩ := Option.bind_eq_some_iff.mp made
      split at test
      next => cases Option.some.inj test; exact compiled_rows_fit execution preset generated id
      next => contradiction
    next => contradiction

end SP1Clean.Export.BootInstructionRows
