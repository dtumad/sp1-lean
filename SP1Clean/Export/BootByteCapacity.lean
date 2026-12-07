import SP1Clean.Export.BootByteRows

/-! # Public capacities of the compiled Byte and Range provider bank

The funding pass generates one row per distinct valid input key, then pads each
provider independently. The final boot opening retains exactly those row arrays.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics Machine FormalModel Soundness ByteProviderDemand
attribute [local irreducible] NativeShard.assembly SpatialReads.assembly ByteFunding.replace

private theorem fundedByteHeight (ctx : InstalledAssembly.Context) (w : EnsembleWitness (base ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads w))) (j : Fin 23) :
    let funded := fundedBase ctx w typed
    (funded.tables[32 + j.val]'(by rw [← funded.same_length,withEventCounter_count]; omega)).length ≤
      2 ^ operandBits (WriteByteProviderInstallation.provider j) := by
  intro funded
  let counted := accountReads w
  let paid := ByteFunding.replace ctx counted typed
  let i : Fin (base ctx).tables.length := ⟨32 + j.val,by rw [withEventCounter_count]; omega⟩
  have cells := CumulativeInstallation.project_rows (base ctx) (dispatchSlot ctx) paid i
  have hp : 32 + j.val < paid.tables.length := by rw [← paid.same_length,withCumulativeResources_count]; omega
  have hi : counted.heights.length = 123 := by
    change (counted.tables.map Table.length).length = 123
    rw [List.length_map,← counted.same_length,withCumulativeResources_count]
  have pre : (counted.heights.take 32).length = 32 := by simp [hi]
  have atHeight := congrArg (fun heights : List Nat => heights[32 + j.val]?) (ByteFunding.heights ctx counted typed)
  rw [List.getElem?_append_right (by omega),pre,show 32 + j.val - 32 = j.val by omega,
    List.getElem?_append_left (by rw [List.length_map]; exact j.isLt),List.getElem?_map,
    List.getElem?_eq_getElem (show j.val < all.length from j.isLt), Option.map_some] at atHeight
  change (paid.tables.map Table.length)[32 + j.val]? = _ at atHeight
  rw [List.getElem?_map,List.getElem?_eq_getElem hp,Option.map_some] at atHeight
  exact (congrArg List.length cells).trans_le ((Option.some.inj atHeight).trans_le
    (ByteFunding.provider_height_le ctx counted typed (WriteByteProviderInstallation.provider j)))
end SP1Clean.Export.NativeShard.SpatialReads.HostResources

namespace SP1Clean.Export.BootByteRows
open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen BootExecution Soundness
open NativeShard NativeShard.SpatialReads
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

/-- Each provider can store every possible operand in its own byte or range domain. -/
def releaseHeight (j : Fin 23) := 2 ^ ByteProviderDemand.operandBits (WriteByteProviderInstallation.provider j)

/-- The data-only compiler installs the funded provider rows at their public heights. -/
theorem compiled_rows_fit {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (Payload.assembly ctx)}
    (built : SparseTape.compileBoundary? ctx events = some w) (j : Fin 23) :
    ((slot ctx j).table w).length ≤ releaseHeight j := by
  let i := 32 + j.val
  have bounds : 32 ≤ i ∧ i < 55 := by dsimp [i]; omega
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
    obtain ⟨_,_,_,_,base,_,computed,_⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty Fp) (.empty Fp)
    obtain ⟨typed,kept⟩ := Payload.compiled_funded_cells execution preset (computed rfl rfl) made
    have equal := finalCells.trans (kept i (by omega))
    have right : i < (HostResources.fundedBase ctx base typed).tables.length := by
      rw [← EnsembleWitness.same_length,withEventCounter_count]; omega
    have left : i < out.tables.length := by rw [← out.same_length,Payload.table_count]; omega
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,Option.map_some,Option.map_some] at equal
    exact (congrArg List.length (Option.some.inj equal)).trans_le (HostResources.fundedByteHeight ctx base typed j)
  next => contradiction

/-- The same public bound holds on the exact opening returned by the public boot compiler. -/
theorem compiled_opening_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (id : Fin 23) :
    ((slot (context c w.hints w.native.target) id).table w.rows).length ≤ releaseHeight id := by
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

end SP1Clean.Export.BootByteRows
