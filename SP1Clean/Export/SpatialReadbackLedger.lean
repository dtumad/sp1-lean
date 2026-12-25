module

public import SP1Clean.Export.SpatialReadLedgers
public import SP1Clean.Export.WriteSourceLedger
import ToClean.Air.TableEvaluation

/-! # The whole readback ledger of the 31 genuine spatial publishers

The registered source classification includes the regenerated finalizers and every
ordinary, host and refresh source. The three widened source-boundary slots are silent
on readback. The counted temporal supplier at 98 is its only reader.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen WriteProbe AccessInventory WriteSourceRegistry SnapshotMemoryEnsemble

variable (ctx : InstalledAssembly.Context)
private abbrev prior := withSources ctx.image ctx.source ctx.target ctx.rebasedHintQueue
private abbrev native := base ctx.image ctx.source ctx.target ctx.rebasedHintQueue

private theorem widen_silent {c : Component SP1Field}
    (member : c ∈ OrderedGaps.gapComponents ctx.source.sail.memorySnapshot) : readbackChannel.toRaw ∉ c.circuit.channels := by
  obtain ⟨id,present,rfl⟩ := List.mem_map.mp member
  intro used
  rcases OrderedGaps.provider_channels _ _ used with old | changed
  · have registered : (viewFor (p := SP1Prime) ctx.source.sail.memorySnapshot id).component ∈ (native ctx).tables.take 3 := by
      have h := congrArg (List.take 3) (WriteSourceRegistry.boundary_prefix ctx.image ctx.source ctx.target ctx.rebasedHintQueue)
      rw [List.take_take] at h
      rw [show (native ctx).tables.take 3 = OrderedGaps.originalComponents ctx.source.sail.memorySnapshot from h]
      exact List.mem_map_of_mem present
    exact readback_absent ctx.image ctx.source ctx.target ctx.rebasedHintQueue
      ((native ctx).tables_channels _ (List.mem_of_mem_take registered) old)
  · exact (by decide : (readbackChannel (p := SP1Prime)).toRaw.name ≠ (OrderedMemoryGap.channel (p := SP1Prime)).name) (congrArg RawChannel.name changed)

private theorem after_head (i : ℕ) (later : 3 ≤ i) :
    (OrderedGaps.gapComponents ctx.source.sail.memorySnapshot ++ (prior ctx).tables.drop 3)[i]? = (prior ctx).tables[i]? := by
  have size : (OrderedGaps.gapComponents ctx.source.sail.memorySnapshot).length = 3 := rfl
  rw [List.getElem?_append_right (by omega),size,List.getElem?_drop,Nat.add_sub_of_le later]

attribute [local irreducible] WriteSourceRegistry.base WriteSourceRegistry.withSources NativeShard.assembly OrderedGaps.assembly

private theorem not_publisher {i : ℕ} (none : sourceAt i = Option.none) {c : Component SP1Field}
    (selected : (prior ctx).tables[i]? = some c) : readbackChannel.toRaw ∉ c.circuit.channels := by
  have same : (prior ctx).tables[i]? = (native ctx).tables[i]? := by
    rw [prior,WriteSourceRegistry.tables_eq,List.getElem?_mapIdx]
    change ((native ctx).tables[i]?).map (decorate i) = _
    cases found : (native ctx).tables[i]? <;> simp only [Option.map_none,Option.map_some,decorate,none,Option.elim_none]
  have seen := List.mem_of_getElem? (same.symm.trans selected)
  exact fun used => readback_absent ctx.image ctx.source ctx.target ctx.rebasedHintQueue ((native ctx).tables_channels c seen used)

private theorem fields (id : Source) (t : Table SP1Field) (reg : t.component = AccessInventory.original id) :
    (publish id t reg).component = publisher id ∧ (publish id t reg).table = t.table := by
  cases id <;> exact ⟨rfl,rfl⟩

/-- The complete prefix ledger retains the 31 original generated source ledgers up to
physical group order. Every inactive and repeated occurrence is retained. -/
theorem readback_sources (w : EnsembleWitness (OrderedGaps.assembly ctx)) (original : Source → Table SP1Field)
    (reg : ∀ id, (original id).component = AccessInventory.original id)
    (cells : ∀ id, (w.tables.map Table.table)[position id]? = some (original id).table) :
    ((w.tables.take (packetWindow ctx).start).flatMap (·.interactionsWith readbackChannel.toRaw)).Perm (sources.flatMap (fun id =>
      (publish id (original id) (reg id)).interactionsWith readbackChannel.toRaw)) := by
  let rows := w.tables.take (packetWindow ctx).start
  have n : rows.length = 98 := by
    have size := w.same_length.symm.trans (OrderedGaps.table_count ctx)
    simp only [rows,List.length_take,size]; rfl
  have shape := source_prefix ctx w
  apply readback_slots rows n
  intro i
  let t := rows[i.val]
  have selected : rows[i.val]? = some t := List.getElem?_eq_getElem i.isLt
  have who := congrArg (fun xs : List (Component SP1Field) => xs[i.val]?) shape
  change (rows.map Table.component)[i.val]? =
    (OrderedGaps.gapComponents ctx.source.sail.memorySnapshot ++ (prior ctx).tables.drop 3)[i.val]? at who
  rw [List.getElem?_map,selected,Option.map_some] at who
  cases choice : sourceAt i.val with
  | some id =>
    have pos := position_of_sourceAt choice
    have after : 3 ≤ i.val := by
      rcases WriteMixedSourceTables.finalizer_or_later id with ⟨ram,rfl⟩ | later
      · cases ram <;> rw [← pos] <;> decide
      · omega
    rw [after_head ctx i.val after,← pos,publisher_at] at who
    have found := cells id
    have small : i.val < 98 := n ▸ i.isLt
    have originalAt : w.tables[i.val]? = some t := (List.getElem?_take_of_lt small (l := w.tables)).symm.trans selected
    rw [pos,List.getElem?_map,originalAt,Option.map_some] at found
    have pub := fields id (original id) (reg id)
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply Table.interactionsWith_eq_of_rows t _ _ ((Option.some.inj found).trans pub.2.symm)
    rw [Option.some.inj who,pub.1]
  | none =>
    apply t.interactionsWith_nil_of_channel_not_mem
    by_cases earlier : i.val < 3
    · have first : i.val < (OrderedGaps.gapComponents ctx.source.sail.memorySnapshot).length := earlier
      rw [List.getElem?_append_left first] at who
      exact widen_silent ctx (List.mem_of_getElem? who.symm)
    · rw [after_head ctx i.val (by omega)] at who
      exact not_publisher ctx choice who.symm

variable {ctx} (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block) {original : Source → Table SP1Field} {reg}
    (cert : b.Certified ctx original reg)

/-- The complete end-to-end readback channel has one counted temporal supplier and all
31 originally registered publisher arrays at the generated heights. -/
theorem whole_readback (cells : ∀ id, (w.tables.map Table.table)[position id]? = some (original id).table) :
    let spatial := install ctx w b.previous b.added cert.previous_roles cert.added_roles
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    CheckedLedger (full.interactionsWith readbackChannel.toRaw) (b.point.length + (records original).length) := by
  intro spatial full
  let readers := b.point.interactionsWith readbackChannel.toRaw
  let pubs := sources.flatMap (fun id => (publish id (original id) (reg id)).interactionsWith readbackChannel.toRaw)
  have fullEq := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events readbackChannel.toRaw
    (SpatialReads.readback_registered ctx)
  change full.interactionsWith readbackChannel.toRaw = spatial.interactionsWith readbackChannel.toRaw at fullEq
  have baseEq := install_ledger ctx w b.previous b.added cert.previous_roles cert.added_roles readbackChannel.toRaw
  change spatial.interactionsWith readbackChannel.toRaw = _ at baseEq
  rw [show w.verifierInteractionsWith readbackChannel.toRaw = [] from readback_verifier_silent ctx _,readback_tail ctx w,
    List.nil_append,List.append_nil,List.append_assoc,← List.flatMap_append,readback_role b cert.previous_roles cert.added_roles] at baseEq
  have prefixPaid := readback_sources ctx w original reg cells
  change ((w.tables.take (packetWindow ctx).start).flatMap (·.interactionsWith readbackChannel.toRaw)).Perm pubs at prefixPaid
  have perm := ((List.Perm.of_eq (fullEq.trans baseEq)).trans (prefixPaid.append_right readers)).trans List.perm_append_comm
  apply cert.readback.of_perm
  simpa only [AccessInventory.ledger,List.flatMap_cons,List.flatMap_map] using perm

end SP1Clean.Export.NativeShard.SpatialReads
