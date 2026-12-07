import SP1Clean.Export.BootHintOpening
import ToClean.Air.DemandHeightInterval
import SP1Clean.Export.BoundaryPayloadCompiledCells

/-! # Public sizes of the outgoing snapshot readers in compiled boot executions

The ordered memory compiler visits each touched register or RAM word once. The spatial,
resource and payload installations preserve the actual padded arrays. Registers fit 32
rows. RAM fits the public event budget plus the number of words the host can write,
rounded to the native demand height.
-/

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WriteProbe.SparseBoundary

private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

private theorem counted_cells {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {base : EnsembleWitness (SpatialReads.withEventCounter ctx)}
    (built : countedWitness? execution preset = some base) (i : Nat) (early : i < 98) :
    (base.tables.map Table.table)[i]? = ((SparseTape.orderedWitness execution preset).tables.map Table.table)[i]? := by
  unfold countedWitness? countedBlock? at built
  obtain ⟨block,_,rfl⟩ := Option.map_eq_some_iff.mp built
  rw [ProgramCounterInstallation.compile_arrays,List.getElem?_append_left
    (by rw [List.length_map,← EnsembleWitness.same_length,SpatialReads.table_count]; omega)]
  exact install_original ctx _ _ _ _ _ i early

/-- Public capacities of the outgoing register and RAM membership readers. -/
def targetReaderCapacity (limits : ResourceLimits) (ram : Bool) : Nat :=
  if ram then WitnessGeneration.demandHeight (limits.events + limits.writeBytes / 8) else 32

/-- The data-only compiler respects the public capacity on both outgoing readers,
including repeated visits to the same location and all power-of-two padding. -/
theorem compiled_target_rows {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {w : EnsembleWitness (Payload.assembly ctx)}
    (built : SparseTape.compileBoundary? ctx events = some w) (ram : Bool) :
    ((targetCheckSlot ctx ram).table w).length ≤ targetReaderCapacity ctx.limits ram := by
  let i := WriteMixedFixedResources.position (.check ram)
  have bounds : 94 ≤ i ∧ i ≤ 95 := by cases ram <;> decide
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
    obtain ⟨mixed,route,packets,ps,base,_,computed,_⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty Fp) (.empty Fp)
    let counted := computed rfl rfl
    let native := execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)
    let needed := !(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty
    let ts := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed)
      (registerRequests needed) (.empty Fp) (.empty Fp)
    have actual := (finalCells.trans (Payload.compiled_publisher_cells execution preset counted made i (by omega) (Or.inr (by omega)))).trans
      (counted_cells execution preset counted i (by omega))
    rw [SparseTape.orderedWitness_eq execution preset route ps] at actual
    have original := OrderedGaps.snapshot_client_cells ctx native route (.empty Fp) (.empty Fp) packets
      (SparseTape.nativeWitness execution preset) .check ram
    have rows := actual.trans original
    have within : i < out.tables.length := by rw [← out.same_length,Payload.table_count]; omega
    rw [List.getElem?_map,List.getElem?_eq_getElem within,Option.map_some] at rows
    let checker := SnapshotClients.table ctx native route (.empty Fp) (.empty Fp) (registerRequests needed) .check ram
    have same : ((targetCheckSlot ctx ram).table out).length = checker.length := congrArg List.length (Option.some.inj rows)
    have fits := terminal_count_fit ram ctx.source.sail.memorySnapshot _ (registerRequests needed)
      (MixedMemoryHistory.canonical native route) (.empty Fp) (.empty Fp)
    have height : checker.length = WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length :=
      MixedTargetMemory.checkTable_length ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot ram ts (.empty Fp) fits
    rw [same,height]
    cases ram
    · exact (terminal_native_heights native route needed (.empty Fp) (.empty Fp)).1
    · unfold ts
      rw [ram_count_eq _ _ _ (MixedMemoryHistory.addresses_in_layout native route) (.empty Fp) (.empty Fp)]
      apply WitnessGeneration.demandHeight_mono
      have steps := execution.1.1.work.1
      have writes := execution.1.1.2.2.1 .writeBytes
      exact (MixedMemoryHistory.touched_cells_le native route).trans (Nat.add_le_add steps (Nat.div_le_div_right writes))
  next => contradiction

/-- The public allocation covers the concrete opening produced by the external boot compiler. -/
theorem compiled_opening_reader_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (ram : Bool) :
    ((targetCheckSlot (context c w.hints w.native.target) ram).table w.rows).length ≤ targetReaderCapacity c.limits ram := by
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
      next => cases Option.some.inj test; exact compiled_target_rows execution preset generated ram
      next => contradiction
    next => contradiction

end SP1Clean.Export.BootExecution
