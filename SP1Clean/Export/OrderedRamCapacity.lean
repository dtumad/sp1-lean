module

public import SP1Clean.Export.OrderedSnapshotCompilation
public import SP1Clean.Export.InstalledFixedPreset
import SP1Clean.Export.WriteSparseByteCapacity
import SP1Clean.Proofs.Completeness.MixedRamFootprint

/-! # Physical Byte reservation of the three ordered RAM tables

Source initialization, finalization and target checking share one distinct RAM inventory.
Its height follows from one RAM operand per CPU step and eight write bytes per HINT_READ word.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Circuit Air.Flat TraceGen Semantics Soundness Machine FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary

attribute [local irreducible] NativeShard.assembly assembly

private theorem after_boundaries {α : Type*} (sources finals old : List α) (hs : sources.length = 3) (hf : finals.length = 3) :
    (sources ++ (finals ++ old.drop 6))[95]? = old[95]? := by
  rw [List.getElem?_append_right (by omega),hs,List.getElem?_append_right (by omega),hf,List.getElem?_drop]

private theorem byte_count_at {ens : Ensemble SP1Field SP1PublicIO} (w : EnsembleWitness ens)
    {i n width : Nat} {c : Component SP1Field} (component : ens.tables[i]? = some c)
    (size : w.heights[i]? = some n) (cost : c.channelWidth Channels.byteChannel.toRaw = width) :
    w.tables[i]?.map (fun t => (t.interactionsWith Channels.byteChannel.toRaw).length) = some (n * width) := by
  have reg := congrArg (fun cs : List (Component SP1Field) => cs[i]?) w.tables_map_component
  change (w.tables.map Table.component)[i]? = ens.tables[i]? at reg
  rw [List.getElem?_map,component] at reg
  obtain ⟨t,placed,rfl⟩ := Option.map_eq_some_iff.mp reg
  change (w.tables.map Table.length)[i]? = some n at size
  rw [List.getElem?_map,placed,Option.map_some,Option.some.injEq] at size
  rw [placed,Option.map_some,Table.interactionsWith_length,size,cost]

/-- The padded touched-cell demand fits the ordered RAM tables at the installed preset. -/
theorem touched_height {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed) :
    WitnessGeneration.demandHeight
      (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events mixed)).card ≤ 2^22 := by
  have work := MixedMemoryHistory.touched_cells_le (run.mono (InstalledAssembly.nativeBounds preset)) routed
  have cpu : events.length ≤ 2^21 := run.work.1.trans preset.1
  have writes : executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .writeBytes ≤ 2^24 :=
    (run.2.2.1 .writeBytes).trans preset.2.2.2.1
  apply WitnessGeneration.demandHeight_le_pow
  omega

/-- At the fixed-provider preset the three actual Byte ledgers cost exactly 106 sites
per padded distinct touched cell. Together they use at most 444,596,224 occurrences. -/
theorem ram_byte_reservation {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet) (old : EnsembleWitness (NativeShard.assembly ctx)) :
    let native := run.mono (InstalledAssembly.nativeBounds preset)
    let trace := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let ht := WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells trace).card
    let w := withSnapshots ctx native routed data hint packets old
    let cost (i : Nat) := w.tables[i]?.map (fun t => (t.interactionsWith Channels.byteChannel.toRaw).length)
    ht ≤ 2^22 ∧ cost 1 = some (ht * 53) ∧ cost 4 = some (ht * 9) ∧ cost 95 = some (ht * 44) ∧
      ht * 53 + ht * 9 + ht * 44 ≤ 444596224 := by
  intro native trace ht w cost
  have bounded : ht ≤ 2^22 := touched_height run preset routed
  let s := ctx.source.sail.memorySnapshot
  let last := ctx.rebasedHintQueue
  obtain ⟨first,final,target⟩ := WriteSparseByteCapacity.ram_widths ctx.image ctx.source ctx.target last
  let init := OrderedMemoryGapProviders.component (p := SP1Prime) s .ram
  have sourceWidth : init.channelWidth Channels.byteChannel.toRaw = 53 := by
    apply Eq.trans _ first
    exact congrArg List.length (OrderedMemoryGapProviders.interactions s .ram Channels.byteChannel.toRaw (fun eq =>
      Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq)))
  have finalWidth : (WriteSourceRegistry.publisher (p := SP1Prime) (.finalizer true)).channelWidth Channels.byteChannel.toRaw = 9 := by
    apply Eq.trans _ final
    exact congrArg List.length (WriteProbe.final_original_interactions true Channels.byteChannel.toRaw (fun eq =>
      Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq)))
  have heights := boundary_heights ctx native routed data hint packets old true
  dsimp only at heights
  rw [ram_count_eq _ _ _ (MixedMemoryHistory.addresses_in_layout native routed) data hint] at heights
  have installed : (assembly ctx).tables[95]? = some (MixedTargetMemory.checkComponent ctx.target.sail.memorySnapshot true) := by
    rw [boundary_layout,after_boundaries _ _ _ rfl rfl]
    exact SnapshotClients.registered ctx .check true
  refine ⟨bounded,byte_count_at w (i := 1) (c := init) ?_ heights.1 sourceWidth,
    byte_count_at w (i := 4) ?_ heights.2.1 finalWidth,byte_count_at w installed heights.2.2 target,by omega⟩
  · rw [boundary_layout]; rfl
  · rw [boundary_layout]; rfl

end SP1Clean.Export.NativeShard.OrderedGaps
