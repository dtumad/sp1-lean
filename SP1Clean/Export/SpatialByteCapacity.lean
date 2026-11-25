import SP1Clean.Export.OrderedRamCapacity
import SP1Clean.Export.SpatialCumulativeResources
import SP1Clean.Export.WriteObserverByteReaders
import ToClean.Air.SelectedFootprint

/-! # Shared Byte capacity of touched RAM and aligned WRITE words

Five physical tables share one Byte ledger. The RAM initializer, finalizer and target
checker use the same distinct-cell height. The buffer-word table and its octet decoder
use the same aligned-read height. Every padded row spends its full circuit width.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics TraceGen Soundness
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw

variable (ctx : InstalledAssembly.Context)

private theorem retains (i : ℕ) (inside : i < 120) (rom : i ≠ 6) (dispatcher : i ≠ 106) :
    (withCumulativeResources ctx).tables[i]? = (assembly ctx).tables[i]? := by
  change (((withEventCounter ctx).tables.set 106 _ ++ [_,_])[i]?) = _
  rw [List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; omega),List.getElem?_set_ne dispatcher.symm]
  change (((assembly ctx).tables.set 6 _ ++ [_])[i]?) = _
  rw [List.getElem?_append_left (by rw [List.length_set,table_count]; omega),List.getElem?_set_ne rom.symm]

private theorem observer_at (i : ℕ) (inside : i < 19) :
    (NativeShard.assembly ctx).tables[98 + i]? = (WriteObservationAssembly.tables ctx.source ctx.target)[i]? := by
  let last := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let src := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target last
  have size : src.tables.length = 98 := by
    rw [show src.tables = _ from WriteSourceRegistry.tables_eq ..,List.length_mapIdx,WriteSourceRegistry.base_length]
  rw [original_components]
  change ((src.tables ++ WriteObservationAssembly.tables ctx.source ctx.target) ++ [_])[98 + i]? = _
  rw [List.getElem?_append_left (by rw [List.length_append,size]; change 98 + i < 98 + 19; omega),
    List.getElem?_append_right (by omega),size]
  simp

attribute [local irreducible] NativeShard.assembly assembly withEventCounter withCumulativeResources

/-- Exact Byte widths at the five positions on the 123-table spatial accounting registry. -/
theorem shared_byte_widths :
    let ws := (withCumulativeResources ctx).tables.map (·.channelWidth byte)
    ws[1]? = some 53 ∧ ws[4]? = some 9 ∧ ws[95]? = some 44 ∧ ws[102]? = some WriteObservationAssembly.observerByteWidths[4] ∧
      ws[104]? = some WriteObservationAssembly.observerByteWidths[6] := by
  intro ws
  let last := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  obtain ⟨initial,final,check⟩ := WriteSparseByteCapacity.ram_widths ctx.image ctx.source ctx.target last
  have init : (OrderedMemoryGapProviders.component (p := SP1Prime) ctx.source.sail.memorySnapshot .ram).channelWidth byte = 53 :=
    (congrArg List.length (OrderedMemoryGapProviders.interactions _ .ram byte (fun eq =>
      Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq)))).trans initial
  have fin : (WriteSourceRegistry.publisher (.finalizer true)).channelWidth byte = 9 :=
    (congrArg List.length (WriteProbe.final_original_interactions true byte (fun eq =>
      Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq)))).trans final
  have first : (assembly ctx).tables[1]? = some (OrderedMemoryGapProviders.component ctx.source.sail.memorySnapshot .ram) := by
    rw [(appended ctx).tables,List.getElem?_append_left (by rw [OrderedGaps.table_count]; decide),OrderedGaps.boundary_layout]
    rfl
  have fourth : (NativeShard.assembly ctx).tables[4]? = some (WriteSourceRegistry.publisher (.finalizer true)) := by
    rw [← List.getElem?_take_of_lt (by decide : 4 < 6),OrderedGaps.boundary_prefix]
    rfl
  have widths := WriteObservationAssembly.observer_byte_widths ctx.image ctx.source ctx.target last
  have word := congrArg (fun xs : List ℕ => xs[4]?) widths
  have octet := congrArg (fun xs : List ℕ => xs[6]?) widths
  dsimp only [ws]
  simp only [List.getElem?_map] at word octet ⊢
  rw [retains ctx 1 (by decide) (by decide) (by decide),first,Option.map_some,init,
      retains ctx 4 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),
      fourth,Option.map_some,fin,retains ctx 95 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),
      show (NativeShard.assembly ctx).tables[95]? = some (MixedTargetMemory.checkComponent ctx.target.sail.memorySnapshot true)
        from SnapshotClients.registered ctx .check true,Option.map_some,check,
      retains ctx 102 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),observer_at ctx 4 (by decide),
      retains ctx 104 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),observer_at ctx 6 (by decide)]
  exact ⟨rfl,rfl,rfl,word,octet⟩

/-- The physical heights of the three RAM clients and the two aligned-word clients. -/
structure SharedByteHeights (heights : List ℕ) (ram words : ℕ) : Prop where
  initializer : heights[1]? = some ram
  finalizer : heights[4]? = some ram
  target : heights[95]? = some ram
  buffer : heights[102]? = some words
  decoder : heights[104]? = some words

private theorem cost_at {ens : Ensemble F SP1PublicIO} (w : EnsembleWitness ens) (i : Fin w.tables.length)
    {h k : ℕ} (height : w.heights[i.val]? = some h)
    (width : (ens.tables.map (·.channelWidth byte))[i.val]? = some k) :
    w.tables[i.val].length * w.tables[i.val].component.channelWidth byte = h * k := by
  change (w.tables.map Table.length)[i.val]? = _ at height
  rw [← w.tables_map_component,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem i.isLt] at width
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at height
  exact congrArg₂ Nat.mul (Option.some.inj height) (Option.some.inj width)

private def slotIndex (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 123) : Fin w.tables.length :=
  ⟨i.val, by rw [w.same_length.symm.trans (withCumulativeResources_count ctx)]; exact i.isLt⟩

/-- Original RAM initialization, finalization and target checks, followed by the two
observer tables generated at the padded aligned-word height. -/
def sharedByteSlots (w : EnsembleWitness (withCumulativeResources ctx)) : List (Fin w.tables.length) :=
  [slotIndex ctx w 1, slotIndex ctx w 4, slotIndex ctx w 95, slotIndex ctx w 102, slotIndex ctx w 104]

/-- Exact number of evaluated Byte interactions on the five selected physical tables,
including every disabled row. The observer widths come from the installed inventory. -/
theorem shared_byte_cost (w : EnsembleWitness (withCumulativeResources ctx)) {ram words : ℕ}
    (heights : SharedByteHeights w.heights ram words) :
    ((sharedByteSlots ctx w).map (fun i => (w.tables[i.val].interactionsWith byte).length)).sum =
      106 * ram + WriteObservationAssembly.alignedWordByteWidth * words := by
  let pos := slotIndex ctx w
  let cost (i : Fin w.tables.length) := w.tables[i.val].length * w.tables[i.val].component.channelWidth byte
  obtain ⟨a,b,c,d,e⟩ := shared_byte_widths ctx
  simp only [Table.interactionsWith_length]
  change cost (pos 1) + (cost (pos 4) + (cost (pos 95) + (cost (pos 102) + (cost (pos 104) + 0)))) = _
  rw [show cost (pos 1) = ram * 53 from cost_at w _ heights.initializer a,
    show cost (pos 4) = ram * 9 from cost_at w _ heights.finalizer b,
    show cost (pos 95) = ram * 44 from cost_at w _ heights.target c,
    show cost (pos 102) = words * _ from cost_at w _ heights.buffer d,
    show cost (pos 104) = words * _ from cost_at w _ heights.decoder e,
    Nat.mul_comm WriteObservationAssembly.alignedWordByteWidth words,
    WriteObservationAssembly.alignedWordByteWidth,Nat.mul_add]
  omega

/-- The selected distinct slots charge their physical cost to the common Byte ledger. -/
theorem shared_byte_lower_bound (w : EnsembleWitness (withCumulativeResources ctx)) {ram words : ℕ}
    (heights : SharedByteHeights w.heights ram words) :
    106 * ram + WriteObservationAssembly.alignedWordByteWidth * words ≤ (w.interactionsWith byte).length := by
  have unique : (sharedByteSlots ctx w).Nodup := by
    apply List.Nodup.of_map Fin.val
    change [1,4,95,102,104].Nodup
    decide
  rw [← shared_byte_cost ctx w heights]
  simp only [Table.interactionsWith_length]
  exact (w.selected_table_cost_le _ unique byte).trans_eq (w.channelOccurrences_eq_length byte)

private theorem next_height {n k : ℕ} (large : 2^k < n) : 2^(k+1) ≤ WitnessGeneration.demandHeight n := by
  obtain ⟨e,eq⟩ := WitnessGeneration.demandHeight_power (Nat.ne_of_gt ((Nat.zero_le _).trans_lt large))
  have lt := large.trans_le (WitnessGeneration.demandHeight_bounds n).1
  rw [eq,Nat.pow_lt_pow_iff_right (by decide)] at lt
  exact eq ▸ Nat.pow_le_pow_right (by decide) lt

/-- No public header can pass this registry at the compiler's padded RAM and aligned-read
heights above the two thresholds, irrespective of the other 118 physical heights. -/
theorem no_statement_at_shared_byte_heights {heights : List ℕ} {touched probes : ℕ}
    (sites : SharedByteHeights heights (WitnessGeneration.demandHeight touched) (WitnessGeneration.demandHeight probes))
    (ram : 2^21 < touched) (words : 2^27 < probes) (header : SP1PublicIO F) :
    ¬ (withCumulativeResources ctx).Statement .logUp header heights := by
  rintro ⟨fit,w,_,rfl,_,_⟩
  have lower := shared_byte_lower_bound ctx w sites
  change 106 * _ + 7 * _ ≤ _ at lower
  have wc := shared_byte_widths ctx
  have tbl := List.getElem?_map ▸ wc.1
  obtain ⟨c,registered,hw⟩ := Option.map_eq_some_iff.mp tbl
  have positive : 0 < (c.operations.interactionsWith byte).length := by change 0 < c.channelWidth byte; omega
  obtain ⟨i,member⟩ := List.length_pos_iff_exists_mem.mp positive
  have selected := List.mem_filter.mp member
  have same : i.channel = byte := by simpa using selected.2
  have declared := (withCumulativeResources ctx).tables_channels c (List.mem_of_getElem? registered)
    (c.circuit.channels_subset c.rowInputVar c.rowOffset (List.mem_map_of_mem (c.interactions_eq ▸ selected.1)))
  have cap := of_decide_eq_true ((w.interactionsFit_iff .logUp).mp fit byte (same ▸ declared))
  change (w.interactionsWith byte).length < SP1Prime at cap
  have a := next_height ram
  have b := next_height words
  have field : SP1Prime ≤ 106 * 2^22 + 7 * 2^28 := by decide
  omega

end SP1Clean.Export.NativeShard.SpatialReads
