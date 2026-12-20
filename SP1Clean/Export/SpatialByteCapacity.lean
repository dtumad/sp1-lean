module

import SP1Clean.Export.OrderedRamCapacity
public import SP1Clean.Export.SpatialCumulativeResources
public import SP1Clean.Export.WriteObserverByteReaders
import SP1Clean.Proofs.Completeness.WriteQuietByteCost
import ToClean.Air.SelectedFootprint
import SP1Clean.Export.WriteObserverByteCapacity
import SP1Clean.Export.WriteSparseByteCapacity

/-! # Shared Byte capacity of touched RAM and aligned WRITE words

Five physical tables share one Byte ledger. The RAM initializer, finalizer and target
checker use the same distinct-cell height. The buffer-word table and its octet decoder
use the same aligned-read height. Every padded row spends its full circuit width.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics TraceGen Soundness

variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] NativeShard.assembly assembly withEventCounter withCumulativeResources

/-- Every spatial resource witness has an empty Byte ledger at its untouched-memory opening. -/
theorem opening_byte_ledger (w : EnsembleWitness (withCumulativeResources ctx)) :
    ((openingSlot ctx).table w).interactionsWith Channels.byteChannel.toRaw = [] :=
  WriteProbe.QuietOpening.no_byte _ _ ((openingSlot ctx).table_component w)

/-- Exact Byte widths at the five positions on the 123-table spatial accounting registry. -/
theorem shared_byte_widths :
    let ws := (withCumulativeResources ctx).tables.map (·.channelWidth Channels.byteChannel.toRaw)
    ws[1]? = some 53 ∧ ws[4]? = some 9 ∧ ws[95]? = some 44 ∧ ws[102]? = some WriteObservationAssembly.observerByteWidths[4] ∧
      ws[104]? = some WriteObservationAssembly.observerByteWidths[6] := by
  intro ws
  let last := ctx.rebasedHintQueue
  obtain ⟨initial,final,check⟩ := WriteSparseByteCapacity.ram_widths ctx.image ctx.source ctx.target last
  have init : (OrderedMemoryGapProviders.component (p := SP1Prime) ctx.source.sail.memorySnapshot .ram).channelWidth Channels.byteChannel.toRaw = 53 :=
    (congrArg List.length (OrderedMemoryGapProviders.interactions _ .ram Channels.byteChannel.toRaw (fun eq =>
      Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq)))).trans initial
  have fin : (WriteSourceRegistry.publisher (.finalizer true)).channelWidth Channels.byteChannel.toRaw = 9 :=
    (congrArg List.length (WriteProbe.final_original_interactions true Channels.byteChannel.toRaw (fun eq =>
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
  rw [resource_component_at ctx 1 (by decide) (by decide) (by decide),first,Option.map_some,init,
      resource_component_at ctx 4 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),
      fourth,Option.map_some,fin,resource_component_at ctx 95 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),
      show (NativeShard.assembly ctx).tables[95]? = some (MixedTargetMemory.checkComponent ctx.target.sail.memorySnapshot true)
        from SnapshotClients.registered ctx .check true,Option.map_some,check,
      resource_component_at ctx 102 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),NativeShard.observer_component ctx 4 (by decide),
      resource_component_at ctx 104 (by decide) (by decide) (by decide),retained_at ctx (by decide) (by decide),NativeShard.observer_component ctx 6 (by decide)]
  exact ⟨rfl,rfl,rfl,word,octet⟩

/-- The physical heights of the three RAM clients and the two aligned-word clients. -/
structure SharedByteHeights (heights : List ℕ) (ram words : ℕ) : Prop where
  initializer : heights[1]? = some ram
  finalizer : heights[4]? = some ram
  target : heights[95]? = some ram
  buffer : heights[102]? = some words
  decoder : heights[104]? = some words

private theorem cost_at {ens : Ensemble SP1Field SP1PublicIO} (w : EnsembleWitness ens) (i : Fin w.tables.length)
    {h k : ℕ} (height : w.heights[i.val]? = some h)
    (width : (ens.tables.map (·.channelWidth Channels.byteChannel.toRaw))[i.val]? = some k) :
    w.tables[i.val].length * w.tables[i.val].component.channelWidth Channels.byteChannel.toRaw = h * k := by
  change (w.tables.map Table.length)[i.val]? = _ at height
  rw [← w.tables_map_component,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem i.isLt] at width
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at height
  exact congrArg₂ Nat.mul (Option.some.inj height) (Option.some.inj width)

/-- Transport a registered position to the corresponding physical table in the cumulative witness. -/
@[expose] def cumulativeSlotIndex (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 123) : Fin w.tables.length :=
  ⟨i.val, by rw [w.same_length.symm.trans (withCumulativeResources_count ctx)]; exact i.isLt⟩

/-- Original RAM initialization, finalization and target checks, followed by the two
observer tables generated at the padded aligned-word height. -/
@[expose] def sharedByteSlots (w : EnsembleWitness (withCumulativeResources ctx)) : List (Fin w.tables.length) :=
  let pos := cumulativeSlotIndex ctx w
  [pos 1, pos 4, pos 95, pos 102, pos 104]

/-- Exact number of evaluated Byte interactions on the five selected physical tables,
including every disabled row. The observer widths come from the installed inventory. -/
theorem shared_byte_cost (w : EnsembleWitness (withCumulativeResources ctx)) {ram words : ℕ}
    (heights : SharedByteHeights w.heights ram words) :
    ((sharedByteSlots ctx w).map (fun i => (w.tables[i.val].interactionsWith Channels.byteChannel.toRaw).length)).sum =
      106 * ram + WriteObservationAssembly.alignedWordByteWidth * words := by
  let pos := cumulativeSlotIndex ctx w
  let cost (i : Fin w.tables.length) := w.tables[i.val].length * w.tables[i.val].component.channelWidth Channels.byteChannel.toRaw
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
    106 * ram + WriteObservationAssembly.alignedWordByteWidth * words ≤ (w.interactionsWith Channels.byteChannel.toRaw).length := by
  have unique : (sharedByteSlots ctx w).Nodup := by
    apply List.Nodup.of_map Fin.val
    change [1,4,95,102,104].Nodup
    decide
  rw [← shared_byte_cost ctx w heights]
  simp only [Table.interactionsWith_length]
  exact (w.selected_table_cost_le _ unique Channels.byteChannel.toRaw).trans_eq (w.channelOccurrences_eq_length Channels.byteChannel.toRaw)

end SP1Clean.Export.NativeShard.SpatialReads
