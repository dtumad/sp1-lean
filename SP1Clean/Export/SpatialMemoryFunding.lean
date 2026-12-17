module

import SP1Clean.Export.SpatialMemoryRegistry
public import SP1Clean.Export.MixedPhysicalMemoryCapacity
import SP1Clean.Export.OrderedSnapshotSources
public import SP1Clean.Export.SpatialHintReadCapacity
import SP1Clean.Export.SpatialRetainedLedgers
public import SP1Clean.Export.CheckedLedger
import ToClean.Air.TableSlotEvaluation

/-! # Funding SP1Memory on the physically installed mixed-execution witness

The widened source banks preserve the original ledger on the same built rows. Each
remaining owner is located by its registered physical slot. The event-counted compiler
therefore checks the complete memory transfer history including all physical padding.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.MemoryFunding
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteProbe.AccessInventory WriteSourceRegistry WriteObservationAssembly OrderedMemoryGapProviders

private theorem original_slot {ctx : InstalledAssembly.Context} (w : EnsembleWitness (OrderedGaps.assembly ctx))
    (i : Fin 98) (later : 3 ≤ i.val) (generated : Table SP1Field)
    (registered : (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).tables[i.val]? = some generated.component)
    (cells : (w.tables.map Table.table)[i.val]? = some generated.table) :
    (atIndex w ⟨i.val,i.isLt.trans (by decide)⟩).interactionsWith memoryChannel.toRaw = generated.interactionsWith memoryChannel.toRaw := by
  let j : Fin 118 := ⟨i.val,i.isLt.trans (by decide)⟩
  have found : w.tables[i.val]? = some (atIndex w j) := List.getElem?_eq_getElem (by rw [← w.same_length,OrderedGaps.table_count]; exact j.isLt)
  rw [List.getElem?_map,found,Option.map_some] at cells
  apply spatial_original_ledger ctx i later _ generated _ registered (Option.some.inj cells) memoryChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide))
  rw [(appended ctx).tables,List.getElem?_append_left (by rw [OrderedGaps.table_count];exact j.isLt),
    ← w.tables_map_component,List.getElem?_map,found,Option.map_some]

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private theorem source_before (ram : Bool) :
    let r := execution.1.mono bounds
    let old := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let w := OrderedGaps.withSnapshots ctx r.1 routed data hint packets old
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    (atIndex w (if ram then 1 else 0)).interactionsWith memoryChannel.toRaw = (MixedPhysicalMemory.initial r routed keys data hint ram).interactionsWith memoryChannel.toRaw := by
  intro r old w keys
  let s := ctx.source.sail.memorySnapshot
  let tape := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let ts := terminals s tape keys data hint
  let reads := WriteBuffer.packetRows (p := SP1Prime) events packets
  let opens := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells tape) (ts.map Terminal.key).toArray reads
  let fit := terminal_count_fit ram s tape keys (MixedMemoryHistory.canonical r.1 routed) data hint
  let original := MixedPhysicalMemory.initial r routed keys data hint ram
  let funded := fundedInitial s ram ts data fit (openingEdges opens)
  let i : Fin 118 := if ram then 1 else 0
  have placed : (OrderedGaps.assembly ctx).tables[i.val]? = some funded.component := by
    rw [OrderedGaps.boundary_layout]
    cases ram <;> rfl
  have cells : (w.tables.map Table.table)[i.val]? = some funded.table := by
    unfold w OrderedGaps.withSnapshots
    rw [OrderedGaps.install_arrays]
    cases ram <;> rfl
  have present : w.tables[i.val]? = some (atIndex w i) := List.getElem?_eq_getElem (by rw [← w.same_length,OrderedGaps.table_count]; exact i.isLt)
  rw [List.getElem?_map,present,Option.map_some] at cells
  have who : (atIndex w i).component = funded.component := by
    rw [← w.tables_map_component,List.getElem?_map,present,Option.map_some] at placed
    exact Option.some.inj placed
  refine (Table.interactionsWith_eq_of_rows (atIndex w i) funded memoryChannel.toRaw (Option.some.inj cells) (congrArg (fun c : Component SP1Field => c.operations.interactionsWith memoryChannel.toRaw) who)).trans ?_
  cases ram
  · exact fundedTable_preserves s .registers original rfl (openingEdges opens) memoryChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide))
  · exact fundedTable_preserves s .ram original rfl (openingEdges opens) memoryChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide))

/-- Every physically installed Memory interaction occurs in the independently generated, signed ledger. -/
theorem evaluated :
    let r := execution.1.mono bounds
    let old := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let w := OrderedGaps.withSnapshots ctx r.1 routed data hint packets old
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    (w.interactionsWith memoryChannel.toRaw).Perm (MixedPhysicalMemory.ledger r routed keys data hint) := by
  intro r old w keys
  let tables := WriteMixedSourceTables.sourcesForKeys r routed data hint keys
  have sources (id : Source) : (atIndex w (index id)).interactionsWith memoryChannel.toRaw = (tables id).interactionsWith memoryChannel.toRaw := by
    have later : 3 ≤ position id := by
      rcases WriteMixedSourceTables.finalizer_or_later id with ⟨ram,rfl⟩ | later
      · cases ram <;> decide
      · omega
    exact original_slot w (publisherIndex id) later (tables id)
      ((original_at ctx.image ctx.source ctx.target ctx.rebasedHintQueue id).trans (congrArg some (WriteMixedSourceTables.sourcesForKeys_registered r routed data hint keys id).symm))
      (OrderedGaps.source_arrays (ctx := ctx) execution bounds routed data hint packets prepared id)
  have halt : (atIndex w 57).interactionsWith memoryChannel.toRaw = (MixedHaltPadding.table ctx.source ctx.target data).interactionsWith memoryChannel.toRaw := by
    apply original_slot w (57 : Fin 98) (by decide)
    · exact WriteMixedControlTables.registered_at ctx.image ctx.source ctx.target ctx.rebasedHintQueue .haltPadding
    · change (w.tables.map Table.table)[57]? = some (MixedHaltPadding.table ctx.source ctx.target data).table
      rw [show (w.tables.map Table.table)[57]? = (old.tables.map Table.table)[57]? from
        OrderedGaps.retained_arrays ctx r.1 routed data hint packets old 57 (by decide) (by decide)]
      exact funded_control_cells (ctx := ctx) execution bounds routed data hint packets prepared .haltPadding
  have reg : (atIndex w 0).interactionsWith memoryChannel.toRaw = (MixedPhysicalMemory.initial r routed keys data hint false).interactionsWith memoryChannel.toRaw :=
    source_before (ctx := ctx) execution bounds routed data hint packets prepared false
  have ram : (atIndex w 1).interactionsWith memoryChannel.toRaw = (MixedPhysicalMemory.initial r routed keys data hint true).interactionsWith memoryChannel.toRaw :=
    source_before (ctx := ctx) execution bounds routed data hint packets prepared true
  have all := participants w
  apply all.trans
  apply List.Perm.of_eq
  change _ = ((_ ++ _) ++ (_ ++ _)) ++ (_ ++ _)
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.flatMap_map,
    List.append_nil, sources, halt, reg, ram, List.append_assoc]
  rfl

/-- The actual event-counted mixed witness checks the complete Memory channel in the release prime field. -/
theorem compiled (block added : List (Table SP1Field)) (roles : block.map Table.component = packetComponents)
    (extraRows : added.map Table.component = extra ctx) :
    let r := execution.1.mono bounds
    let needed := !(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty
    let old := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let w := OrderedGaps.withSnapshots ctx r.1 routed data hint packets old
    let spatial := install ctx w block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    CheckedLedger (event.interactionsWith memoryChannel.toRaw) (MixedPhysicalMemory.ledger r routed (registerRequests needed) data hint).length := by
  intro r needed old w spatial event
  have packet (c : Component SP1Field) (used : c ∈ packetComponents) : memoryChannel.toRaw ∉ c.circuit.channels := by
    simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> intro mem <;> exact (of_decide_eq_true rfl : (memoryChannel (p := SP1Prime)).toRaw.name ∉ _) (List.mem_map_of_mem (f := RawChannel.name) mem)
  have addedOff (c : Component SP1Field) (used : c ∈ extra ctx) : memoryChannel.toRaw ∉ c.circuit.channels := by
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> intro mem
    all_goals
      have listed := List.mem_map_of_mem (f := RawChannel.name) mem
      change "SP1Memory" ∈ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _ at listed
      rw [QuietOpening.source,ByteMemory.wordTable] at listed
      exact (of_decide_eq_true rfl : "SP1Memory" ∉ _) listed
  rw [event_prior ctx w block added roles extraRows memoryChannel.toRaw (registered ctx) packet addedOff]
  refine CheckedLedger.of_perm ?_ (evaluated (ctx := ctx) execution bounds routed data hint packets prepared)
  exact CheckedLedger.of_size_lt rfl ((MixedPhysicalMemory.capacity r routed needed data hint).trans_lt (by decide))
    (MixedPhysicalMemory.balanced r routed (registerRequests needed) data hint)

end SP1Clean.Export.NativeShard.SpatialReads.MemoryFunding
