module

import SP1ToMathlib.ListFilterMap
public import SP1Clean.Export.SpatialReadInstallation
public import SP1Clean.Export.OrderedSnapshotSources

/-! # Retention of the original observer rows by spatial snapshot installation

The fourteen roles after the replaced packet prefix retain their original arrays at
their registered positions. The appended immutable declaration uses its own channel.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly

section
open WriteProbe WriteSourceRegistry
variable (ctx : InstalledAssembly.Context)

/-- Rebuilding the snapshot clients leaves every array from the start of the observer
onward untouched. All snapshot roles are registered in the original supervisor. -/
theorem observer_cell_retained {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx)) (i : ℕ) :
    ((OrderedGaps.withSnapshots ctx run routed data hint packets w).tables.map Table.table)[(packetWindow ctx).start + i]? =
      (w.tables.map Table.table)[(packetWindow ctx).start + i]? := by
  have after : 98 ≤ (packetWindow ctx).start + i := Nat.le_add_right 98 i
  apply OrderedGaps.retained_arrays ctx run routed data hint packets w _ (Nat.le_trans (by decide : 6 ≤ 98) after)
  cases found : SnapshotClients.roleAt ((packetWindow ctx).start + i) with
  | none => rfl
  | some pair =>
    obtain ⟨role, ram⟩ := pair
    have original := WriteMixedFixedResources.registered_at ctx.image ctx.source ctx.target
      ctx.rebasedHintQueue (role.resource ram)
    have inside := (List.getElem?_eq_some_iff.mp original).1
    rw [SnapshotClients.positionOfRole found, base_length] at inside
    exact (Nat.not_lt_of_ge after inside).elim

end

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] OrderedGaps.assembly NativeShard.assembly SpatialReads.assembly
  OrderedGaps.withSnapshots fundedWitness WriteSourceRegistry.base WriteObservationAssembly.preprocessing

/-- Every suffix of the nineteen observation tables retains its original occurrences
through snapshot reconstruction. The appended declaration serves its own channel. -/
theorem ordered_observer_slice (skip : ℕ) (ch : RawChannel SP1Field) (outside : ch ≠ CommitmentDeclaration.channel.toRaw) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    (ordered.tables.drop ((packetWindow ctx).start + skip)).flatMap (·.interactionsWith ch) =
      (suffix.drop skip).flatMap (·.interactionsWith ch) := by
  intro initial ordered
  obtain ⟨observers, tail, parts, roles, last⟩ :=
    List.map_eq_append_iff.mp (observer_suffix_components ctx ordered)
  obtain ⟨declaration, rfl, source⟩ := List.map_eq_singleton_iff.mp last
  have silent : declaration.interactionsWith ch = [] := by
    apply declaration.interactionsWith_nil_of_channel_not_mem
    rw [source]
    exact fun used => outside (List.mem_singleton.mp used)
  rw [← List.drop_drop]
  refine List.flatMap_drop_eq_of_map_eq_append (Table.interactionsWith · ch) skip (later := [[]]) ?_ rfl
  rw [parts, List.map_append, List.map_singleton, silent, List.append_cancel_right_eq]
  have components := roles.trans prepared.registered.symm
  apply List.ext_getElem
  · simpa only [List.length_map] using congrArg List.length components
  intro i left right
  have here : i < observers.length := by simpa only [List.length_map] using left
  have there : i < suffix.length := by simpa only [List.length_map] using right
  have role := List.getElem_of_eq components (i := i) (by rwa [List.length_map])
  rw [List.getElem_map, List.getElem_map] at role
  have generated : (initial.tables.map Table.table)[(packetWindow ctx).start + i]? = some suffix[i].table := by
    unfold initial fundedWitness
    apply assembled_suffix_cells (ctx := ctx) (i := i) execution data
    rw [List.getElem?_map, List.getElem?_eq_getElem there, Option.map_some]
  have cells : (ordered.tables.map Table.table)[(packetWindow ctx).start + i]? = some suffix[i].table :=
    (observer_cell_retained ctx (execution.1.1.mono bounds) routed data hint packets initial i).trans generated
  rw [List.getElem?_map, ← List.getElem?_drop, parts, List.getElem?_append_left here,
    List.getElem?_eq_getElem here, Option.map_some] at cells
  rw [List.getElem_map, List.getElem_map]
  exact Table.interactionsWith_eq_of_rows observers[i] suffix[i] ch (Option.some.inj cells) (by rw [role])

/-- The fourteen observer roles after the replaced spatial block retain their exact ledger. -/
theorem retained_observer_ledger (ch : RawChannel SP1Field) (outside : ch ≠ CommitmentDeclaration.channel.toRaw) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    (ordered.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)).flatMap (·.interactionsWith ch) =
      (suffix.drop (packetWindow ctx).count).flatMap (·.interactionsWith ch) :=
  ordered_observer_slice execution bounds routed data hint packets prepared (packetWindow ctx).count ch outside

end SP1Clean.Export.NativeShard.SpatialReads
