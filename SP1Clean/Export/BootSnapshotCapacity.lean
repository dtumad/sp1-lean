module

public import SP1Clean.Export.BootCompiledRows
import ToClean.Air.DemandHeightInterval
import SP1Clean.Proofs.Completeness.MixedRamFootprint

/-! # Public sizes of the outgoing snapshot readers in compiled boot executions

The ordered memory compiler visits each touched register or RAM word once. The spatial,
resource and payload installations preserve the actual padded arrays. Registers fit 32
rows. RAM fits the public event budget plus the number of words the host can write,
rounded to the native demand height.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WriteProbe.SparseBoundary

attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

/-- Public capacities of the outgoing register and RAM membership readers. -/
@[expose] def targetReaderCapacity (limits : ResourceLimits) (ram : Bool) : Nat :=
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
  obtain ⟨mixed,route,packets,ps,base,_,computed,_⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty SP1Field) (.empty SP1Field)
  let counted := computed rfl rfl
  let native := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
  let needed := !(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty
  let ts := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed)
    (registerRequests needed) (.empty SP1Field) (.empty SP1Field)
  have actual := (compiled_counted_cells execution preset counted built i (by omega) (Or.inr (by omega))).trans
    (counted_cells execution preset counted i (by omega))
  rw [SparseTape.orderedWitness_eq execution preset route ps] at actual
  have original := OrderedGaps.snapshot_client_cells ctx native route (.empty SP1Field) (.empty SP1Field) packets
    (SparseTape.nativeWitness execution preset) .check ram
  have rows := actual.trans original
  have within : i < w.tables.length := by rw [← w.same_length,Payload.table_count]; omega
  rw [List.getElem?_map,List.getElem?_eq_getElem within,Option.map_some] at rows
  let checker := SnapshotClients.table ctx native route (.empty SP1Field) (.empty SP1Field) (registerRequests needed) .check ram
  have same : ((targetCheckSlot ctx ram).table w).length = checker.length := congrArg List.length (Option.some.inj rows)
  have fits := terminal_count_fit ram ctx.source.sail.memorySnapshot _ (registerRequests needed)
    (MixedMemoryHistory.canonical native route) (.empty SP1Field) (.empty SP1Field)
  have height : checker.length = WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length :=
    MixedTargetMemory.checkTable_length ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot ram ts (.empty SP1Field) fits
  rw [same,height]
  cases ram
  · exact (terminal_native_heights native route needed (.empty SP1Field) (.empty SP1Field)).1
  · unfold ts
    rw [ram_count_eq _ _ _ (MixedMemoryHistory.addresses_in_layout native route) (.empty SP1Field) (.empty SP1Field)]
    apply WitnessGeneration.demandHeight_mono
    have steps := execution.1.1.work.1
    have writes := execution.1.1.2.2.1 .writeBytes
    exact (MixedMemoryHistory.touched_cells_le native route).trans (Nat.add_le_add steps (Nat.div_le_div_right writes))

/-- The public allocation covers the concrete opening produced by the external boot compiler. -/
theorem compiled_opening_reader_fits {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c}
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (built : compileOpened? c hs = some w) (ram : Bool) :
    ((targetCheckSlot (context c w.hints w.native.target) ram).table w.rows).length ≤ targetReaderCapacity c.limits ram := by
  have execution := (w.native.execution_of_check (compileOpened?_accepted built).2).1
  exact compiled_target_rows execution preset (compileOpened?_rows built) ram

end SP1Clean.Export.BootExecution
