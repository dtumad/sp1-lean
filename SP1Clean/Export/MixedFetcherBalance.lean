module

public import SP1Clean.Export.MixedInstructionCapacity
import SP1Clean.Proofs.Completeness.MixedSyscallFetches
public import SP1Clean.Proofs.Completeness.InstalledProgramFetches

/-! # Chronological ROM requests of the mixed instruction tables

The signed sum on each Program payload is computed from the complete 26 physical
fetcher ledgers. Stable bucketing permutes the active chronological sequence, and
every disabled occurrence contributes zero to the field sum.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedProgramFetches
open Circuit Air.Flat Semantics Machine FormalModel.Shard Channels

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent} {limits : ResourceLimits}
    (run : AdmissibleExecution limits SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)

/-- Filtering the partial ROM decoder over the tape gives exactly one chronological message per row. -/
theorem messages_eq_filterMap : messages run routed = rows.filterMap (fetch? image) := by
  unfold messages
  conv_rhs => rw [← List.attach_map_subtype_val rows,List.filterMap_map]
  rw [← List.filterMap_eq_map]
  apply List.filterMap_congr rfl
  intro r _
  exact Option.some_get _

/-- Read the ECALL subsequence from the same chronological ROM decoder. -/
@[expose] def syscallFetch? (image : ProgramImage) (r : MixedCompiledRow) : Option (ProgramMsg SP1Field) :=
  match r with
  | .ordinary _ => none
  | .syscall .. => fetch? image r

private theorem partition_fetches (rs : List MixedCompiledRow) (value : RoutedEvent → ProgramMsg SP1Field)
    (agrees : ∀ r, .ordinary r ∈ rs → fetch? image (.ordinary r) = some (value r.routed)) :
    (((rs.filterMap MixedCompiledRow.ordinaryObservation?).map value) ++ rs.filterMap (syscallFetch? image)).Perm
      (rs.filterMap (fetch? image)) := by
  induction rs with
  | nil => rfl
  | cons head tail ih =>
    have rest := ih (fun r mem => agrees r (List.mem_cons_of_mem _ mem))
    cases head with
    | ordinary row =>
      simp only [List.filterMap_cons,MixedCompiledRow.ordinaryObservation?,syscallFetch?,agrees row List.mem_cons_self,
        List.map_cons,List.cons_append]
      exact rest.cons _
    | syscall f c call =>
      cases h : fetch? image (.syscall f c call) <;>
        simp only [List.filterMap_cons,MixedCompiledRow.ordinaryObservation?,syscallFetch?,h]
      · exact rest
      · exact List.perm_middle.trans (rest.cons _)

/-- The ordinary and ECALL subsequences recover the authenticated ROM message multiset. -/
theorem partition (value : RoutedEvent → ProgramMsg SP1Field)
    (agrees : ∀ r, .ordinary r ∈ rows → fetch? image (.ordinary r) = some (value r.routed)) :
    (((rows.filterMap MixedCompiledRow.ordinaryObservation?).map value) ++ rows.filterMap (syscallFetch? image)).Perm
      (messages run routed) := by
  rw [messages_eq_filterMap]
  exact partition_fetches rows value agrees

end SP1Clean.TraceGen.MixedProgramFetches

namespace SP1Clean.Export.WriteMixedSourceTables
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteProbe.AccessInventory WriteSourceRegistry

/-- The decoded Program request of an actual active row generated at its table's local data. -/
@[expose] noncomputable def activeProgram (id : InstructionChipId) (gen : ProverData SP1Field) (hint : ProverHint SP1Field) (e : id.Event) : ProgramMsg SP1Field :=
  InstalledInstructionTables.programPayload id gen ((ProtectedOrdinaryReceipt.component id).buildRow
    (InstalledInstructionTables.activeInput id e) gen hint)

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (keys : List ℕ)

/-- The active fetcher interactions permute the chronological ROM tape, retaining the complete payload and all duplicates. -/
theorem fetcher_program_perm
    (decoded : ∀ r, .ordinary r ∈ rows → MixedProgramFetches.fetch? image (.ordinary r) =
      some (activeProgram r.routed.id ((sourcesForKeys run routed data hint keys) (.ordinary r.routed.id)).data hint r.routed.event)) :
    let src := sourcesForKeys run routed data hint keys
    (((instructionFetchers src).flatMap (·.interactionsWith programChannel.toRaw)).filter (fun i => decide (i.mult ≠ 0))).Perm
      ((MixedProgramFetches.messages run.1 routed).map programChannel.pulledValue) := by
  intro src
  let value (r : RoutedEvent) := activeProgram r.id (src (.ordinary r.id)).data hint r.event
  let pull := (programChannel (p := SP1Prime)).pulledValue
  let ordinary := rows.filterMap MixedCompiledRow.ordinaryObservation?
  obtain ⟨rs,emitted,_,ready⟩ := releaseAdmissibleExecution_instructionBuckets run
  rw [routeObservations?,routed,Option.map_some] at emitted
  obtain rfl := Option.some.inj emitted
  have placed (id : InstructionChipId) :
      ((src (.ordinary id)).interactionsWith programChannel.toRaw).filter (fun i => decide (i.mult ≠ 0)) =
        (EventBuckets.ofChronological ordinary id).map (fun e => pull (value ⟨id,e⟩)) :=
    InstalledInstructionTables.active_program id _ data hint ((heights run routed).ordinary id) (ready id).2
  have ecall :
      ((src (.host .ecall)).interactionsWith programChannel.toRaw).filter (fun i => decide (i.mult ≠ 0)) =
        (rows.filterMap (MixedProgramFetches.syscallFetch? image)).map pull :=
    MixedSyscallTable.active_program_fetches run.1 routed data hint (heights run routed).ecall
  have grouped := (EventBuckets.physical_perm ordinary).map (fun r => pull (value r))
  simp only [EventBuckets.physical,List.map_flatMap,List.map_map,Function.comp_def] at grouped
  have chronological := (MixedProgramFetches.partition run.1 routed value decoded).map pull
  simp only [List.map_append,List.map_map,Function.comp_def] at chronological
  simp only [instructionFetchers,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.filter_append,List.filter_flatMap,placed,ecall]
  exact (grouped.append_right _).trans chronological

private theorem full_balance (ledger : List (Interaction SP1Field)) (msg : Array SP1Field) :
    balanceOf ledger msg = balanceOf (ledger.filter fun i => decide (i.mult ≠ 0)) msg := by
  induction ledger with
  | nil => rfl
  | cons i xs ih =>
    by_cases empty : i.mult = 0
    · have zero : i.signedMult = 0 := by cases h : i.direction <;> simp [Interaction.signedMult,h,empty]
      simp [empty,balanceOf_cons,zero,ih]
    · simp [empty,balanceOf_cons,ih]

/-- The full physical fetch ledgers have the chronological signed sum on every Program payload. -/
theorem fetcher_program_sum
    (decoded : ∀ r, .ordinary r ∈ rows → MixedProgramFetches.fetch? image (.ordinary r) =
      some (activeProgram r.routed.id ((sourcesForKeys run routed data hint keys) (.ordinary r.routed.id)).data hint r.routed.event))
    (msg : Array SP1Field) :
    balanceOf ((instructionFetchers (sourcesForKeys run routed data hint keys)).flatMap (·.interactionsWith programChannel.toRaw)) msg =
      balanceOf ((MixedProgramFetches.messages run.1 routed).map programChannel.pulledValue) msg :=
  (full_balance _ msg).trans (balanceOf_perm (fetcher_program_perm run routed data hint keys decoded))

end SP1Clean.Export.WriteMixedSourceTables
