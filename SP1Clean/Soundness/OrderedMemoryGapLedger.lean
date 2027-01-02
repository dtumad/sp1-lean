module

public import SP1Clean.Soundness.OrderedMemoryGapProviders
import SP1Clean.Soundness.OrderedMemoryGaps

/-! # Authentication of physical gap publications

The counted source components share the original Memory cursor, row validity, and record
decoder. A nonzero gap occurrence therefore comes from an active row of the very walk
which authenticates all source Memory records.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.OrderedMemoryGapProviders

open Circuit Air.Flat Semantics SnapshotMemoryEnsemble

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- The unchanged private order cursor runs on the extended physical components. -/
@[expose] def transition (s : MemorySnapshot) (id : TableId) :
    TransitionView (OrderedBoundary.channel (p := p) channelName) :=
  let old := viewFor (p := p) s id
  { component := component s id
    edge := old.edge
    activity := old.activity
    activity_binary := old.activity_binary
    activity_of_constraints := by
      intro env checked
      apply old.activity_of_constraints env
      simpa only [Operations.ConstraintsHold, constraints, lookups] using checked
    interactions := by
      intro env
      have same := interactions (p := p) s id (OrderedBoundary.channel channelName).toRaw
        (fun eq => (by decide : channelName ≠ "sp1.native.memory_gap") (congrArg RawChannel.name eq))
      exact (congrArg (List.map (AbstractInteraction.eval env)) same).trans (old.interactions env) }

/-- The original strict order, record semantics and terminal endpoint apply to the
counted register, RAM and terminal rows. -/
@[expose] def inventory (s : MemorySnapshot) :
    OrderedMemoryEnsemble.Inventory channelName (MemoryBoundary.SnapshotSpec (p := p) s) where
  Index := TableId
  tableIds := (SnapshotMemoryEnsemble.inventory (p := p) s).tableIds
  viewFor := transition s
  recordFor := SnapshotMemoryEnsemble.recordFor s
  strict := (SnapshotMemoryEnsemble.inventory s).strict
  recordFor_spec := (SnapshotMemoryEnsemble.inventory s).recordFor_spec

variable {PublicIO : TypeMap} [ProvableType PublicIO] (s : MemorySnapshot)
    {aux : List (Component (ZMod p))} {channels : List (RawChannel (ZMod p))}
    {names : (((inventory (p := p) s).views.map (·.component) ++ aux).map (·.circuit.name)).Nodup}
    {chNames : (((OrderedBoundary.channel channelName).toRaw :: channels).map (·.name)).Nodup}
    {registration : ∀ c ∈ (inventory (p := p) s).views.map (·.component) ++ aux,
      c.circuit.channels ⊆ (OrderedBoundary.channel channelName).toRaw :: channels}
    (w : EnsembleWitness ((inventory s).ensemble (PublicIO := PublicIO) aux channels names chNames registration))

/-- Exactly one counted gap push per physical provider or terminal row, retaining all padding. -/
theorem ledger :
    (w.tables.take (inventory (p := p) s).views.length).flatMap (·.interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw) =
      ((inventory s).physicalRows w).map (fun (id,env) =>
        let old := viewFor (p := p) s id
        (OrderedMemoryGap.channel (p := p)).pushedIfValue (env old.activity * env.get old.component.width) (old.edge env)) := by
  have aligned := OrderedBoundaryEnsemble.tables_aligned w
  change List.Forall₂ _ ((inventory s).tableIds.map (inventory s).viewFor) _ at aligned
  rw [List.forall₂_map_left_iff] at aligned
  rw [TransitionView.readIndexedRows_interactions _ (component (p := p) s) _ _ aligned]
  simp only [row_gap, OrderedMemoryEnsemble.Inventory.physicalRows, ← List.map_eq_flatMap]
  rfl

/-- Exact source-side occurrence charge. The registered table heights already include padding. -/
theorem occurrence_count :
    ((w.tables.take (inventory (p := p) s).views.length).flatMap (·.interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw)).length =
      ((w.tables.take (inventory (p := p) s).views.length).map Table.length).sum := by
  rw [ledger s w, List.length_map]
  have aligned := OrderedBoundaryEnsemble.tables_aligned w
  change List.Forall₂ _ ((inventory s).tableIds.map (inventory s).viewFor) _ at aligned
  rw [List.forall₂_map_left_iff] at aligned
  unfold OrderedMemoryEnsemble.Inventory.physicalRows
  generalize (inventory (p := p) s).tableIds = ids at aligned ⊢
  generalize w.tables.take (inventory (p := p) s).views.length = tables at aligned ⊢
  induction aligned with
  | nil => rfl
  | cons same rest ih =>
    simpa only [TransitionView.readIndexedRows,List.zip_cons_cons,List.flatMap_cons,
      List.length_append,List.length_map,List.map_cons,List.sum_cons] using congrArg (_ + ·) ih

/-- A live physical publication excludes every decoded Memory record from the open rank
interval it publishes. The committed count is arbitrary on this soundness direction. -/
theorem publication_excludes_record
    (isolated : ∀ c ∈ aux, (OrderedBoundary.channel channelName).toRaw ∉ c.circuit.channels)
    (valid : ∀ t ∈ w.tables.take (inventory (p := p) s).views.length, t.Spec)
    (balanced : w.BalancedChannel (OrderedBoundary.channel channelName).toRaw)
    (entry : Interaction (ZMod p))
    (found : entry ∈ (w.tables.take (inventory (p := p) s).views.length).flatMap
      (·.interactionsWith (OrderedMemoryGap.channel (p := p)).toRaw)) (live : entry.mult ≠ 0) :
    ∃ edge : Word (ZMod p) × Word (ZMod p), entry.msg = (toElements (M := ProvablePair Word Word) edge).toArray ∧
      ∀ record ∈ (inventory s).records w,
        (MemoryMsg.locOf record).busAddress + 1 ≤ Word.toNat edge.1 ∨
          Word.toNat edge.2 ≤ (MemoryMsg.locOf record).busAddress + 1 := by
  rw [ledger s w] at found
  obtain ⟨⟨id,env⟩,physical,rfl⟩ := List.mem_map.mp found
  let old := viewFor (p := p) s id
  have aligned := OrderedBoundaryEnsemble.tables_aligned w
  have checked := TransitionView.readIndexedRows_spec _ (transition s) _ aligned valid (id,env) physical
  have active : env old.activity = 1 := by
    rcases old.activity_binary env checked with zero | one
    · change env old.activity * env.get old.component.width ≠ 0 at live
      exact (live (by rw [zero,zero_mul])).elim
    · exact one
  refine ⟨old.edge env,rfl,?_⟩
  exact (inventory s).gap_excludes_record w isolated valid balanced (id,env)
    (TransitionView.mem_readIndexedActiveRows.mpr ⟨physical,active⟩)

end SP1Clean.Soundness.OrderedMemoryGapProviders
