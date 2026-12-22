module

import SP1Clean.Proofs.Completeness.WriteStreamPeaks
public import SP1Clean.Export.NativeProgramCounter
public import SP1Clean.Export.NativeShardSoundness
import SP1Clean.Soundness.LocalCoreProgramCount
import ToClean.Air.TableEvaluation

/-! # Event-bounded public soundness for the native eight-handler shard

The Program ROM at slot six keeps the same arrays through the observer, host and CPU
projections. The scalar counter bounds the fetch weight of that exact ROM. The full
registered fetch ledger then bounds the length of the recovered semantic tape in ℕ.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Channels Semantics Machine FormalModel.Shard Soundness HostHintReadCPU NativeCore WriteObservationAssembly
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
variable {ctx : InstalledAssembly.Context}

private theorem registered_observer {ch : RawChannel SP1Field}
    (used : ch ∈ (preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels) :
    ch ∈ (observer ctx).channels := List.mem_append_left _ used

private theorem registered_preprocessing {image : ProgramImage} {source target : ExecutionSnapshot}
    {final : HostHintQueue.State SP1Field} {ch : RawChannel SP1Field}
    (used : ch ∈ (WriteSourceRegistry.base image source target final).channels) :
    ch ∈ (preprocessing image source target final).channels := List.mem_append_right _ (List.mem_cons_of_mem _ used)

attribute [local irreducible] WriteObservationAssembly.withCursors WriteObservationAssembly.preprocessing
  WriteObservationAssembly.assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Recover the native declaration witness under the two verifier-only boundary checks. -/
@[expose] def declarationsOf (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (withDeclarations ctx) :=
  (CommitmentBoundary.checker ctx.commitments).project ((ResourceBoundary.checker ctx.limits ctx.source ctx.target).project w)

/-- The event counter and the two verifier-only boundary checks retain the original
declaration witness with all three raw obligations. -/
theorem eventDeclarations_valid (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    let dec := declarationsOf (ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) w)
    dec.Constraints ∧ dec.InteractionsFit .logUp ∧ dec.Balanced .logUp := by
  obtain ⟨ok, room, paid⟩ := (ProgramCounterInstallation.stage (assembly ctx) ctx.image (programSlot ctx)).valid
    w (endpoint_lookup_free ctx) checked fit raw
  let commitments := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  let resources := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  exact ⟨ok, commitments.project_fit (resources.project_fit room), commitments.project_balance (resources.project_balance paid)⟩

/-- Removing the two public checks and the declaration suffix preserves the
physical rows of each observer table. -/
theorem projectObserver_rows (w : EnsembleWitness (assembly ctx)) (i : Fin (observer ctx).tables.length)
    (room : i.val < w.tables.length) :
    ((projectObserver (declarationsOf w)).tables[i.val]'(by
      rw [← EnsembleWitness.same_length]
      exact i.isLt)).table =
    (w.tables[i.val]'room).table := by
  let commitments := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  let resources := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  have same : (declarationsOf w).tables = w.tables :=
    (commitments.project_tables (ens := withDeclarations ctx) (resources.project w)).trans
      (resources.project_tables (ens := commitments.install (withDeclarations ctx)) w)
  have inside : i.val < (declarationsOf w).tables.length := by
    rw [← EnsembleWitness.same_length]
    exact i.isLt.trans_le (declarationLayout ctx).prefix_length
  exact ((declarationLayout ctx).rows (declarationsOf w) i).trans
    (congrArg Table.table (getElem_congr_coll (i := i.val) (w := inside) same))

/-- Every core table preceding the host-specific HALT suffix recovers its real row arrays
through declaration, observer, receipt and supervisor projection. -/
theorem core_rows_before_halt (w : EnsembleWitness (assembly ctx)) (i : Fin 58)
    (enough : i.val < (cpuCore (projectObserver (declarationsOf w))).tables.length)
    (shifted : i.val < w.tables.length) :
    ((cpuCore (projectObserver (declarationsOf w))).tables[i.val]'enough).table = (w.tables[i.val]'shifted).table := by
  let final := ctx.rebasedHintQueue
  let obs := projectObserver (declarationsOf w)
  let src := (appended ctx.image ctx.source ctx.target final).project (observed obs)
  let old := supervisor (observed obs)
  have before (i : ℕ) (h : i < 58) : i < (WriteSourceRegistry.base ctx.image ctx.source ctx.target final).tables.length := by
    change i < (HostObserved.ensemble ctx.image ctx.source ctx.target final).tables.length
    rw [HostObserved.tables_length]
    omega
  have a := HostObserved.core_rows_before_halt old i enough (by rw [← old.same_length]; exact before i.val i.isLt)
  have b := (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target final).rows src ⟨i.val,before i.val i.isLt⟩
  have c := (appended ctx.image ctx.source ctx.target final).rows (observed obs) ⟨i.val,by
    rw [← (WriteSourceRegistry.sameRows ctx.image ctx.source ctx.target final).length]
    exact before i.val i.isLt⟩
  have d := projectObserver_rows w ⟨i.val,by
    rw [observer_length]; omega⟩ shifted
  exact a.trans (b.trans (c.trans d))

/-- The core Program provider and native endpoint ROM contain identical arrays. -/
theorem program_rows (w : EnsembleWitness (assembly ctx)) :
    (LocalCore.programTable (cpuCore (projectObserver (declarationsOf w)))).table = ((programSlot ctx).table w).table := by
  apply core_rows_before_halt w ⟨6,by decide⟩

/-- The complete decoded CPU tape uses at most the total multiplicity of its physical
Program ROM. This requires only the observer's internally funded channels. -/
theorem carrier_fetch_bound (w : EnsembleWitness (observer ctx)) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) (c : GroundingCarrier (cpuBoundary w)) :
    c.events.length ≤ (((LocalCore.programTable (cpuCore w)).interactionsWith programChannel.toRaw).map Interaction.signedMult).sum.val := by
  let final := ctx.rebasedHintQueue
  let old := supervisor (observed w)
  have original : programChannel.toRaw ∈ (WriteSourceRegistry.base ctx.image ctx.source ctx.target final).channels :=
    core_registered old (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])
  have funded : programChannel.toRaw ∈ (preprocessing ctx.image ctx.source ctx.target final).channels :=
    registered_preprocessing original
  have registered : programChannel.toRaw ∈ (observer ctx).channels := registered_observer funded
  have ledger : (cpuCore w).interactionsWith programChannel.toRaw = w.interactionsWith programChannel.toRaw :=
    (WriteSourceRegistry.core_program_ledger old).trans ((unchanged_ledger (observed w) programChannel.toRaw
      (fun eq => Bool.noConfusion (congrArg (fun k => k.name == "sp1.native.write_readback") eq))
      (of_decide_eq_true rfl)).symm.trans (observed_ledger w programChannel.toRaw funded (of_decide_eq_true rfl)))
  have bounded : (w.interactionsWith programChannel.toRaw).length < SP1Prime := of_decide_eq_true (fit programChannel.toRaw registered)
  have full : LogUpBalanced (w.interactionsWith programChannel.toRaw) := raw programChannel.toRaw registered
    (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl))
    (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl))
  simp only [ExecutionCarrier.events,List.length_map]
  rw [c.exhaustive.length_eq]
  exact LocalCore.events_le_program_weight (cpuCore w) (native_replay_inputs w ok fit raw).coreChecked
    (ledger ▸ bounded) (ledger ▸ full)

/-- The exact WRITE dispatcher sum projected from this particular 119-table witness. -/
@[expose] def eventWitnessReadBytes (w : EnsembleWitness (withEventCounter ctx)) : ℕ :=
  physicalReadBytes (projectObserver (declarationsOf (ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) w)))

/-- The supplied table assignment determines a complete endpoint execution, its bounded
event count and its exact cumulative read work, without a field-width assumption on the sum. -/
theorem eventWitness_soundness (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fitAll : w.InteractionsFit .logUp) (funded : w.Balanced .logUp) :
    ∃ events, ExecutionFacts ctx w.publicInput events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes =
        eventWitnessReadBytes w := by
  have accepted : (withEventCounter ctx).Statement .logUp w.publicInput w.heights :=
    ⟨(w.interactionsFit_iff .logUp).mpr fitAll,w,rfl,rfl,checked,funded⟩
  have previous := endpoint_of_event_statement ctx accepted
  obtain ⟨_,declared,resources⟩ := (statement_iff ctx w.publicInput _).mp previous
  let prior := ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) w
  let dec := declarationsOf prior
  obtain ⟨ok,fit,raw⟩ := eventDeclarations_valid w checked fitAll funded
  obtain ⟨c,facts,reads⟩ := soundness_of_declarations dec rfl ok fit raw declared resources
  have tape := carrier_fetch_bound (projectObserver dec) ((declarationLayout ctx).constraints dec
    (observer_lookup_free ctx) ok) (projectObserver_fit dec fit) (projectObserver_open dec raw).effects c
  have ledger := Table.interactionsWith_eq_of_rows _ _ programChannel.toRaw (program_rows prior) (by
    rw [LocalCore.programTable_component,(programSlot ctx).table_component prior])
  rw [ledger] at tape
  exact ⟨c.events,facts,tape.trans (ProgramCounterInstallation.project_program_budget _ _ _ w checked funded),reads⟩

/-- Raw acceptance supplies the counted execution independently of the physical heights
and the size of the advertised event ceiling. -/
theorem withEventCounter_soundness {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withEventCounter ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧ events.length ≤ ctx.limits.events := by
  obtain ⟨size,w,rfl,rfl,ok,raw⟩ := accepted
  obtain ⟨events,facts,count,_⟩ := eventWitness_soundness w ok ((w.interactionsFit_iff .logUp).mp size) raw
  exact ⟨events,facts,count⟩

/-- Output and hook-request occupancy at every CPU cut respects its public ceiling. -/
theorem ExecutionFacts.stream_peaks {header : SP1PublicIO SP1Field} {events : List ExecutionEvent}
    (facts : ExecutionFacts ctx header events) (kind : ResourceKind) (stream : kind = .requests ∨ kind = .outputBytes) :
    executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events kind ≤ ctx.limits.ceiling kind := by
  have cap := WriteEffects.execution_stream_peaks facts.executes.2 kind stream
  rw [ExecutionSnapshot.resources_realize] at cap
  exact cap.trans (facts.resources.1.2.1 kind)

/-- On this exact counted execution, the remaining release obligations are cumulative
host work and peak live occupancy. Event count and elapsed time have already been measured. -/
theorem ExecutionFacts.counted_release_iff {header : SP1PublicIO SP1Field} {events : List ExecutionEvent}
    (facts : ExecutionFacts ctx header events) (count : events.length ≤ ctx.limits.events) :
    ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ↔
      ∀ k : ResourceKind, k ≠ .events → k ≠ .ticks → k ≠ .requests → k ≠ .outputBytes →
        executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events k ≤ ctx.limits.ceiling k := by
  rw [facts.release_iff_fits]
  refine ⟨fun fit k _ _ _ _ => fit k,?_⟩
  intro rest k
  cases k with
  | events =>
    rw [facts.executes.2.resources_events]
    exact count
  | ticks => exact facts.ticks
  | requests => exact facts.stream_peaks _ (Or.inl rfl)
  | outputBytes => exact facts.stream_peaks _ (Or.inr rfl)
  | _ => exact rest _ (by decide) (by decide) (by decide) (by decide)

end SP1Clean.Export.NativeShard
