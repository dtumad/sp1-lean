module

public import SP1Clean.Export.HintOccupancyProjection
import SP1Clean.Proofs.Operations.HintOccupancySoundness
import SP1Clean.Proofs.Completeness.HintOccupancyTables

/-! # Parent-receipt origins in the installed native suffix tables

The fixed incoming inventory and guarded fresh-node table are the only publishers.
A unit parent pull therefore names a genuine incoming suffix or an active fresh
child with the same complete pointer and both totals.
-/

public section

open Clean hiding Table Step

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics Semantics.HintQueue HintNodeOccupancy WriteObservationAssembly
attribute [local instance 2000] FiniteField.instDecidableEq

private theorem sites (limits : ResourceLimits) (t : Table SP1Field) (role : t.component = stepComponent limits) :
    t.interactionsWith channel.toRaw = (guardedInputs Step t).flatMap Step.occupancySites := by
  simp only [Table.interactionsWith,guardedInputs,List.flatMap_map,role]
  apply List.flatMap_congr
  intro row _
  rw [Operations.interactionValuesWith_eq_filter,physical_values]
  simp [Step.values,Step.occupancySites,Channel.pulledIfValue,Channel.pushedIfValue,
    show (nodeTicket (p := SP1Prime)).toRaw ≠ channel.toRaw from fun h => (by decide : "sp1.native.hint_suffix_node" ≠ "sp1.native.hint_suffix_occupancy") (congrArg RawChannel.name h)]

private theorem allowed {limits : ResourceLimits} {t : Table SP1Field} (role : t.component = stepComponent limits) (ok : t.Constraints)
    (row) (member : row ∈ guardedInputs Step t) : IsBool row.2 ∧ (row.2 = 1 → row.1.parent.Bounded → row.1.Valid limits) := by
  obtain ⟨cell,mem,rfl⟩ := List.mem_map.mp member
  have checked := ok cell mem
  rw [role] at checked
  exact step_valid_of_parent limits _ checked

private theorem fixed_or_fresh {hints : List Bytes} {fixed dynamic : Table SP1Field} {limits : ResourceLimits}
    (first : fixed.component = source hints) (second : dynamic.component = stepComponent limits)
    (fixedOk : fixed.Constraints) (dynamicOk : dynamic.Constraints)
    (paid : BalancedInteractions (fixed.interactionsWith channel.toRaw ++ dynamic.interactionsWith channel.toRaw)) :
    let active := enabledInputs (guardedInputs Step dynamic)
    ∀ r ∈ active, (HintNodeOccupancy.sourceTable hints).Spec r.parent ∨ ∃ q ∈ active,q.child = r.parent := by
  intro active r member
  obtain ⟨row,inFilter,eq⟩ := List.mem_map.mp member
  obtain ⟨inRows,flag⟩ := List.mem_filter.mp inFilter
  have enabled : row.2 = 1 := of_decide_eq_true flag
  have pull : channel.pulledValue r.parent ∈ dynamic.interactionsWith channel.toRaw := by
    rw [sites limits dynamic second]
    apply List.mem_flatMap.mpr ⟨row,inRows,?_⟩
    change row.1 = r at eq
    rw [Step.occupancySites,enabled,eq]
    exact List.mem_cons_self
  obtain ⟨i,used,msg,push⟩ := paid.exists_push_of_pull _ (List.mem_append_right _ pull) ⟨rfl,rfl⟩
  rcases List.mem_append.mp used with old | fresh
  · left
    obtain ⟨cell,mem,atCell⟩ := List.mem_flatMap.mp old
    obtain ⟨record,payload,spec⟩ := (HintNodeOccupancy.sourceTable hints).payload_authenticates channel _ (HintNodeOccupancy.source_height_bound hints).2
      fixed first fixedOk cell mem i atCell push
    have equal : record = r.parent := ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (payload.symm.trans msg))
    exact equal ▸ spec
  · right
    rw [sites limits dynamic second] at fresh
    obtain ⟨q,here,one⟩ := List.mem_flatMap.mp fresh
    obtain ⟨binary,_⟩ := allowed second dynamicOk q here
    rcases List.mem_cons.mp one with receive | another
    · subst i
      rcases binary with off | on
      · exact (push.1 off).elim
      · exact (push.2 rfl on).elim
    · obtain rfl := List.mem_singleton.mp another
      have on : q.2 = 1 := binary.resolve_left fun off => push.1 (show q.2*q.1.readers = 0 by rw [off,zero_mul])
      exact ⟨q.1,List.mem_map_of_mem (f := Prod.fst) (List.mem_filter.mpr ⟨here,decide_eq_true on⟩),
        ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp msg)⟩

attribute [local irreducible] assembly marked

/-- The appended physical suffix consists exactly of these two tables, with their row data
and constraints inherited from the same receiving witness. -/

theorem suffix_pair (ctx : InstalledAssembly.Context) (w : EnsembleWitness (assembly ctx)) :
    ∃ fixed dynamic, w.tables.drop (marked ctx).tables.length = [fixed,dynamic] ∧
      fixed.component = source ctx.source.host.io.hints ∧ dynamic.component = stepComponent ctx.limits := by
  have roles := (appended ctx).suffix_components w
  change _ = [_,_] at roles
  generalize array : w.tables.drop (marked ctx).tables.length = suffix at roles ⊢
  cases suffix with
  | nil => simp at roles
  | cons fixed tail =>
    cases tail with
    | nil => simp at roles
    | cons dynamic tail =>
      simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at roles
      obtain ⟨a,b,rfl⟩ := roles
      exact ⟨fixed,dynamic,rfl,a,b⟩

/-- Every active lookup in an arbitrary accepting 125-table physical witness resolves to an
actual fixed incoming row or an active fresh table row with exactly its complete payload. -/
theorem witness_parents (ctx : InstalledAssembly.Context) (w : EnsembleWitness (assembly ctx))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp)
    {fixed dynamic : Table SP1Field} (pair : w.tables.drop (marked ctx).tables.length = [fixed,dynamic])
    (first : fixed.component = source ctx.source.host.io.hints) (second : dynamic.component = stepComponent ctx.limits) :
    let active := enabledInputs (guardedInputs Step dynamic)
    ∀ r ∈ active,(HintNodeOccupancy.sourceTable ctx.source.host.io.hints).Spec r.parent ∨ ∃ q ∈ active,q.child = r.parent := by
  have suffix {t : Table SP1Field} (m : t ∈ [fixed,dynamic]) : t.Constraints :=
    checked t (List.mem_of_mem_drop (pair ▸ m))
  have paid := EnsembleWitness.balancedChannels_of_balanced fit balance channel.toRaw
    (show channel.toRaw ∈ (assembly ctx).channels by unfold assembly marked; exact List.mem_cons_of_mem _ List.mem_cons_self)
  change BalancedInteractions (w.interactionsWith channel.toRaw) at paid
  rw [(appended ctx).ledger,no_prior_occupancies,pair] at paid
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at paid
  exact fixed_or_fresh first second (suffix List.mem_cons_self) (suffix (List.mem_cons_of_mem _ List.mem_cons_self)) paid

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
