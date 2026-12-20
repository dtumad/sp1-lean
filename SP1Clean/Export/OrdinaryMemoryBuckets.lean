module

import SP1Clean.Export.OrdinaryMemoryPostValues
public import SP1Clean.Proofs.Completeness.OrdinaryMemoryTable
import SP1Clean.Export.OrdinaryMemoryTransfers
public import SP1Clean.Proofs.Completeness.MixedMemoryPosts

/-! # Both sides of the 25 ordinary Memory tables on one released execution

Each physical row is identified at its actual cut of the mixed execution. Reordering the
25 exact stable buckets preserves repeated transfers, including identical register aliases.
-/

public section

open Clean

namespace SP1Clean.Export.OrdinaryMemoryTransfers
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open TraceGen.OrdinaryMemory

/-- Select the genuine CPU instruction accesses contributed by the physical ordinary chips. -/
@[expose] def ordinaryAccesses : MixedCompiledRow → List MemoryHistoryAccess
  | .ordinary r => MixedMemoryHistory.instruction (.ordinary r)
  | .syscall .. => []

/-- The prior or post bus record of a genuine scheduled transfer. -/
@[expose] def message (post : Bool) (a : MemoryHistoryAccess) : MemoryMsg SP1Field :=
  if post then a.pushedEntry.toMemoryMsg else a.pulledEntry.toMemoryMsg

private noncomputable def physical (post : Bool) (r : RoutedEvent) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :=
  let cells := (installedInstruction r.id).buildRow (InstalledInstructionTables.activeInput r.id r.event) data hint
  let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor r.id, cells⟩
  if post then posted r.id row data else opened row data

variable {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution limits SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)

include run routed in
private theorem physical_row (r : CompiledInstructionEvent) (used : .ordinary r ∈ rows)
    (post : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    (physical post r.routed data hint).Perm ((ordinaryAccesses (.ordinary r)).map (message post)) := by
  have fetch := MixedProgramFetches.ordinary_fetch run routed used
  obtain ⟨_, atFetch, listed⟩ := MixedProgramFetches.row_fetch run.1 routed _ used
  cases Option.some.inj (atFetch.symm.trans fetch.1)
  obtain ⟨actual, same, size⟩ := admissibleExecution_routeMixedRows run.1
  have length : rows.length = events.length := Option.some.inj (routed.symm.trans same) ▸ size
  obtain ⟨i, atRow⟩ := List.getElem?_of_mem used
  have inside := (List.getElem?_eq_some_iff.mp atRow).1.trans_eq length
  have present := List.getElem?_eq_getElem inside
  generalize events[i] = event at present
  obtain ⟨before, incoming, next, prefixAt, act, emitted⟩ := routeMixedRows?_at routed present
  cases event with
  | syscall c => cases Option.some.inj (atRow.symm.trans emitted)
  | ordinary =>
    obtain ⟨current, frontier, trajectory, previous, _⟩ := admissibleExecution_mixedAccessPrefix run.1 i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (previous.symm.trans prefixAt))
    obtain ⟨s, n, view, row, earlier, step, projected, made, _, _, _⟩ := admissibleExecution_compile_at run.1 present frontier
    cases Option.some.inj (trajectory.symm.trans earlier)
    cases Option.some.inj (act.symm.trans step.replay)
    obtain ⟨other, result, proj, built, atCut⟩ := emitted
    cases Option.some.inj (projected.symm.trans proj)
    cases Option.some.inj (made.symm.trans built)
    cases Option.some.inj (atCut.symm.trans atRow)
    have valid := fetch.2.1
    have cfg := run.1.1.frame_prefix trajectory
    have enc := run.1.2.1 _ _ _ present trajectory
    have bound := run.1.1.2.clock_at present trajectory
    have finalClock : target.clock < 2 ^ 48 := run.1.2.2.2.2.2.1
    have fit : current.clock < 2 ^ 48 := by change current.clock + 8 ≤ target.clock at bound; omega
    have canonical (t : StampedTouch) (member : t ∈ r.stamped) : t.touch.loc.CanonicalAddress := by
      cases loc : t.touch.loc with
      | reg => trivial
      | ram c =>
        have guest := (enc.2 rfl).guest_ram cfg.1 projected (compileInstructionEvent?_accessPlan made) c (by
          rw [← compileInstructionEvent?_stamped_touches made]
          exact loc ▸ List.mem_map_of_mem (List.mem_map_of_mem member))
        change 2 ^ 16 ≤ c.toNat * 8 ∧ c.toNat * 8 < 2 ^ 48 at guest
        exact ⟨by omega, guest.2⟩
    let id := r.routed.id
    let e := r.routed.event
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    let raw : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    have adapter := (GeneratedInstructionView.of_cells id e data cells ((installedInstruction id).rowInput_buildRow _ data data hint)).2
    have shape := OrdinaryMemory.active id raw data rfl (active_constraints id e valid data data hint)
      (InstalledInstructionTables.active_is_real id e valid data data hint) (adapter ▸ event_imm id e valid)
    have time := (compileInstructionEvent?_coordinates made).1
    cases post
    · have actual := priors projected made enc.1 canonical valid data data hint
      change (raw.consumedMemoryMessages data).Perm _ at actual
      rw [shape.1] at actual
      simp only [ordinaryAccesses, MixedMemoryHistory.instruction, List.map_map, Function.comp_def, time, message, Bool.false_eq_true, ↓reduceIte]
      exact actual
    · have actual := posts run.1.1.1.1.1 step cfg.1 cfg.2.1 (enc.2 rfl) projected made enc.1 fit canonical listed valid data hint
      change (raw.producedMemoryMessages data).Perm _ at actual
      rw [shape.2] at actual
      simp only [ordinaryAccesses, MixedMemoryHistory.instruction, List.map_map, Function.comp_def, time, message, ↓reduceIte]
      exact actual

private theorem compiled_partition {rs : List MixedCompiledRow} (f : RoutedEvent → List (MemoryMsg SP1Field)) (post : Bool)
    (one : ∀ r, .ordinary r ∈ rs → (f r.routed).Perm ((ordinaryAccesses (.ordinary r)).map (message post))) :
    ((rs.filterMap MixedCompiledRow.ordinaryObservation?).flatMap f).Perm ((rs.flatMap ordinaryAccesses).map (message post)) := by
  induction rs with
  | nil => rfl
  | cons head tail ih =>
    have rest := ih (fun r h => one r (List.mem_cons_of_mem _ h))
    cases head with
    | ordinary row =>
      simpa only [List.filterMap_cons, MixedCompiledRow.ordinaryObservation?, List.flatMap_cons, List.map_append] using
        (one row List.mem_cons_self).append rest
    | syscall f clock call => exact rest

include run routed in
/-- Concatenating the actual unit-weight sides of the 25 constructed ordinary tables
recovers exactly the ordinary part of the genuine mixed history. -/
theorem tables (post : Bool) (data : InstructionChipId → ProverData SP1Field) (hint : ProverHint SP1Field)
    (fit : ∀ id, WitnessGeneration.demandHeight (EventBuckets.ofChronological (rows.filterMap MixedCompiledRow.ordinaryObservation?) id).length ≤ UInt64.size) :
    let ranked := rows.filterMap MixedCompiledRow.ordinaryObservation?
    let t (id) := InstalledInstructionTables.table id (EventBuckets.ofChronological ranked id) (data id) hint (fit id)
    (InstructionChipId.all.flatMap (fun id => side post (typedTableInteractionsWith (t id) memoryChannel))).Perm
      ((rows.flatMap ordinaryAccesses).map (message post)) := by
  intro ranked t
  let f (r : RoutedEvent) := physical post r (t r.id).data hint
  have split : (InstructionChipId.all.flatMap (fun id => side post (typedTableInteractionsWith (t id) memoryChannel))) =
      (EventBuckets.physical ranked).flatMap f := by
    rw [EventBuckets.physical, List.flatMap_assoc]
    apply List.flatMap_congr
    intro id _
    rw [List.flatMap_map]
    apply table_side id _ post _ (data id) hint (fit id)
    obtain ⟨ordinary, emitted, _, ready⟩ := releaseAdmissibleExecution_instructionBuckets run
    rw [routeObservations?, routed, Option.map_some] at emitted
    cases Option.some.inj emitted
    exact (ready id).2
  rw [split]
  apply ((EventBuckets.physical_perm ranked).flatMap_right f).trans
  exact compiled_partition f post (fun r h => physical_row run routed r h post _ hint)

end SP1Clean.Export.OrdinaryMemoryTransfers
