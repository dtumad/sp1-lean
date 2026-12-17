module

public import SP1Clean.Export.SpatialQuietOpeningSoundness
import SP1Clean.Soundness.OrderedMemoryGapLedger
import ToClean.Air.AppendedAuthentication
import ToClean.Air.TableEvaluation

/-! # Physical sources of a quiet opening's gap

The two counters and the fixed-word table leave the ordered gap protocol untouched.
Its entire ledger consists of the three incoming Memory tables and the opening table.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness WriteProbe

variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] NativeShard.assembly

private theorem gap_absent : OrderedMemoryGap.channel.toRaw ∉ (NativeShard.assembly ctx).channels :=
  fun used => OrderedGaps.fresh ctx (List.mem_map_of_mem used)

private theorem ordered_gap_ledger (w : EnsembleWitness (OrderedGaps.assembly ctx)) :
    w.interactionsWith OrderedMemoryGap.channel.toRaw = (w.tables.take 3).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) := by
  let narrow := OrderedGaps.erase ctx w
  have empty := narrow.interactionsWith_nil_of_not_registered OrderedMemoryGap.channel.toRaw (gap_absent ctx)
  have verifier := (List.append_eq_nil_iff.mp empty).1
  have same : w.verifierInteractionsWith OrderedMemoryGap.channel.toRaw = narrow.verifierInteractionsWith OrderedMemoryGap.channel.toRaw := by
    change (NativeShard.assembly ctx).verifierOperations.interactionValuesWith OrderedMemoryGap.channel.toRaw w.data.publicEnvironment =
      (NativeShard.assembly ctx).verifierOperations.interactionValuesWith OrderedMemoryGap.channel.toRaw narrow.data.publicEnvironment
    apply Operations.interactionValuesWith_congr
    rfl
  have rest : (w.tables.drop 3).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t used
    apply t.interactionsWith_nil_of_channel_not_mem
    intro emitted
    have later := List.mem_map_of_mem (f := Table.component) used
    rw [List.map_drop, w.tables_map_component] at later
    change t.component ∈ (_ ++ (NativeShard.assembly ctx).tables.drop 3).drop 3 at later
    rw [List.drop_left' (by rfl)] at later
    exact gap_absent ctx ((NativeShard.assembly ctx).tables_channels _ (List.mem_of_mem_drop later) emitted)
  change w.verifierInteractionsWith OrderedMemoryGap.channel.toRaw ++ w.tables.flatMap _ = _
  rw [same,verifier,List.nil_append]
  conv_lhs => rw [← List.take_append_drop 3 w.tables]
  rw [List.flatMap_append,rest,List.append_nil]

/-- All physical gap occurrences in order, including arbitrary provider counts and padding. -/
theorem spatial_gap_ledger (w : EnsembleWitness (withCumulativeResources ctx)) :
    w.interactionsWith OrderedMemoryGap.channel.toRaw = ((projectOrdered ctx w).tables.take 3).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) ++
      ((openingSlot ctx).table w).interactionsWith OrderedMemoryGap.channel.toRaw := by
  have ordered : OrderedMemoryGap.channel.toRaw ∈ (OrderedGaps.assembly ctx).channels := List.mem_cons_self
  have registered : OrderedMemoryGap.channel.toRaw ∈ (assembly ctx).channels := List.mem_cons_of_mem _ ordered
  rw [← projectSpatial_ledger ctx w OrderedMemoryGap.channel.toRaw registered,← ordered_gap_ledger]
  have row := Table.interactionsWith_eq_of_rows _ _ OrderedMemoryGap.channel.toRaw (opening_rows ctx w)
    (by rw [(spatialOpening ctx).table_component,(openingSlot ctx).table_component])
  rw [← row]
  apply (appended ctx).ledger_first (projectSpatial ctx w) OrderedMemoryGap.channel.toRaw (spatialOpening ctx)
    (by change 118 = _; rw [OrderedGaps.table_count]) rfl
  intro c listed
  obtain rfl := List.mem_singleton.mp listed
  change OrderedMemoryGap.channel.toRaw ∉ [(QuietOpening.source ctx.source.sail.memory).channel.toRaw]
  exact fun used => word_channel_absent ctx (List.mem_singleton.mp used ▸ ordered)

private theorem counted_aligned (w : EnsembleWitness (OrderedGaps.assembly ctx)) :
    List.Forall₂ (fun id (t : Table SP1Field) => OrderedMemoryGapProviders.component ctx.source.sail.memorySnapshot id = t.component)
      OrderedGaps.sourceIds (w.tables.take 3) := by
  have eq : OrderedGaps.gapComponents ctx.source.sail.memorySnapshot =
      (w.tables.take 3).map Table.component := by
    rw [List.map_take, w.tables_map_component]
    change _ = (_ ++ (NativeShard.assembly ctx).tables.drop 3).take 3
    rw [List.take_left' (by rfl)]
  simpa only [← List.forall₂_map_left_iff, ← List.forall₂_map_right_iff, List.forall₂_eq_eq_eq] using eq

/-- A checked, active opening matches the two full rank words of an active incoming
register, RAM, or terminal row. Both rows belong to this same physical witness. -/
theorem opening_matches_source (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) (row : Array SP1Field)
    (found : row ∈ ((openingSlot ctx).table w).table) (active : (openingInput row).2 = 1) :
    let s := ctx.source.sail.memorySnapshot
    let r := (openingInput row).1.1
    ∃ selected ∈ TransitionView.readIndexedActiveRows OrderedGaps.sourceIds (SnapshotMemoryEnsemble.viewFor (p := SP1Prime) s)
        ((projectOrdered ctx w).tables.take 3),
      (SnapshotMemoryEnsemble.viewFor s selected.1).edge selected.2 = (r.previous, r.current) := by
  intro s r
  let ordered := projectOrdered ctx w
  let ch := OrderedMemoryGap.channel (p := SP1Prime)
  have signed : w.BalancedChannel OrderedMemoryGap.channel.toRaw :=
    EnsembleWitness.balancedChannels_of_balanced fit balance _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨entry, member, payload, push⟩ := signed.exists_push_of_pull (ch.pulledValue (r.previous,r.current))
    (opening_gap_pull w row found active) ⟨rfl,rfl⟩
  rw [spatial_gap_ledger, List.mem_append] at member
  replace member := member.resolve_right fun h => opening_no_gap_push w checked _ h push
  have aligned := counted_aligned ctx ordered
  rw [TransitionView.readIndexedRows_interactions OrderedGaps.sourceIds
    (OrderedMemoryGapProviders.component s) (ordered.tables.take 3) OrderedMemoryGap.channel.toRaw aligned] at member
  obtain ⟨⟨id,env⟩,physical,emitted⟩ := List.mem_flatMap.mp member
  change entry ∈ (OrderedMemoryGapProviders.component s id).operations.interactionValuesWith OrderedMemoryGap.channel.toRaw env at emitted
  rw [OrderedMemoryGapProviders.row_gap] at emitted
  obtain rfl := List.mem_singleton.mp emitted
  let old := SnapshotMemoryEnsemble.viewFor (p := SP1Prime) s id
  have valid := TransitionView.readIndexedRows_constraints _ _ _ aligned
    (fun t used => projectOrdered_constraints ctx w checked t (List.mem_of_mem_take used)) (id,env) physical
  have bit := (OrderedMemoryGapProviders.transition s id).activity_of_constraints env valid
  have enabled : env old.activity = 1 := by
    rcases bit with zero | one
    · change env old.activity = 0 at zero
      apply False.elim
      apply push.1
      change env old.activity * env.get old.component.width = 0
      rw [zero, zero_mul]
    · exact one
  refine ⟨(id,env), TransitionView.mem_readIndexedActiveRows.mpr ⟨physical,enabled⟩, ?_⟩
  have equal := congrArg (fromElements (M := ProvablePair Word Word)) (Vector.toArray_inj.mp payload)
  simpa only [ProvableType.fromElements_toElements] using equal

end SP1Clean.Export.NativeShard.SpatialReads
