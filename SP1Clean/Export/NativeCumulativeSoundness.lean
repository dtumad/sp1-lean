import SP1Clean.Export.NativeCumulativeShard
import SP1Clean.Export.CumulativeSoundness

/-! # The native event and read ceilings on one complete endpoint execution

Slot 106 is the very same dispatcher through the Program decoration, declaration prefix
and WRITE observer. Its checked payload is the recorded x12 length, so the installed
cumulative read bound applies to the semantic tape reconstructed from this witness.
-/

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat CumulativeBudget Semantics Machine FormalModel.Shard Soundness WriteEffects WriteObservationAssembly
private abbrev F := ZMod SP1Prime
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
attribute [local instance 2000] FiniteField.instDecidableEq
variable {ctx : InstalledAssembly.Context}

/-- Recover the WRITE observer on the original rows of an event-counted public witness. -/
def originalObserver (w : EnsembleWitness (withEventCounter ctx)) :=
  projectObserver (declarationsOf (ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) w))

attribute [local irreducible] WriteObservationAssembly.preprocessing WriteObservationAssembly.withCursors
  WriteObservationAssembly.assembly WriteSourceRegistry.withSources WriteSourceRegistry.base
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

/-- The projected read interpreter sees the actual funded and checked observation history. -/
theorem originalObserver_valid (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (originalObserver w).Constraints ∧ (originalObserver w).InteractionsFit .logUp ∧ DeclarationsOpen (originalObserver w) := by
  let prior := ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) w
  let dec := declarationsOf prior
  have ok : dec.Constraints := ProgramCounterInstallation.project_constraints _ _ _ w (endpoint_lookup_free ctx) checked
  have sized : dec.InteractionsFit .logUp := (CommitmentBoundary.checker ctx.commitments).project_fit
    ((ResourceBoundary.checker ctx.limits ctx.source ctx.target).project_fit (ProgramCounterInstallation.project_fit _ _ _ w fit))
  have paid : dec.Balanced .logUp := (CommitmentBoundary.checker ctx.commitments).project_balance
    ((ResourceBoundary.checker ctx.limits ctx.source ctx.target).project_balance (ProgramCounterInstallation.project_balance _ _ _ w raw))
  exact ⟨(declarationLayout ctx).constraints dec (observer_lookup_free ctx) ok,projectObserver_fit dec sized,projectObserver_open dec paid⟩

/-- Each of the nineteen observation roles is read from its original physical row arrays
on the full native endpoint, including the dispatcher and the private allocation seal. -/
theorem observer_slot_arrays (w : EnsembleWitness (assembly ctx)) (k : Fin 19) :
    ((slot ctx.image ctx.source ctx.target _ k).table (observed (projectObserver (declarationsOf w)))).table =
      (w.tables[98+k.val]'(by rw [← w.same_length,table_count]; omega)).table := by
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let supplied := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target final
  let dis := slot ctx.image ctx.source ctx.target final k
  have size : supplied.tables.length = 98 := by
    rw [show supplied.tables = _ from WriteSourceRegistry.tables_eq ..,List.length_mapIdx,WriteSourceRegistry.base_length]
  have idx : dis.index.val = 98 + k.val := by
    change supplied.tables.length + k.val = 98 + k.val
    rw [size]
  have obsSize : (observer ctx).tables.length = 117 := by
    rw [observer_tables,List.length_append,size]; rfl
  have iObs : 98 + k.val < (observer ctx).tables.length := by omega
  have a := (declarationLayout ctx).rows (declarationsOf w) ⟨98+k.val,iObs⟩
  have inside : dis.index.val < (observed (projectObserver (declarationsOf w))).tables.length := by
    rw [← EnsembleWitness.same_length]
    exact dis.index.isLt
  exact (congrArg Table.table (getElem_congr_idx (c := (observed (projectObserver (declarationsOf w))).tables)
    (w := inside) idx)).trans a

/-- The observer's semantic dispatcher occupies slot 106 on the actual 118-table
endpoint even after its public verifier projections and declaration removal. -/
theorem observer_dispatch_arrays (w : EnsembleWitness (assembly ctx)) :
    ((slot ctx.image ctx.source ctx.target _ 8).table (observed (projectObserver (declarationsOf w)))).table =
      ((TableSlot.ofGetElem? (dispatcher_at ctx)).table w).table := by
  exact observer_slot_arrays w 8

private theorem dispatcher_arrays (w : EnsembleWitness (withEventCounter ctx)) :
    ((slot ctx.image ctx.source ctx.target _ 8).table (observed (originalObserver w))).table = ((eventDispatchSlot ctx).table w).table := by
  let orig := ProgramCounterInstallation.project (assembly ctx) ctx.image (programSlot ctx) w
  exact (observer_dispatch_arrays orig).trans (ProgramCounterInstallation.project_rows (assembly ctx) ctx.image
    (programSlot ctx) w ⟨106,by rw [table_count]; decide⟩)

/-- All gated rows supplied to the new accounting mechanism are exactly the observer's
original physical dispatcher inputs, independent of data-store projection. -/
theorem event_dispatch_rows (w : EnsembleWitness (withEventCounter ctx)) :
    CumulativeInstallation.sourceRows _ (eventDispatchSlot ctx) w =
      guardedInputs Dispatch ((slot ctx.image ctx.source ctx.target _ 8).table (observed (originalObserver w))) := by
  unfold CumulativeInstallation.sourceRows guardedInputs
  simp only [Table.environment,valueFromOffset_fromArray,dispatcher_arrays]

/-- The active charged read magnitudes are exactly the lengths of the corresponding
checked, enabled WRITE dispatches. -/
theorem read_rows (rows : List (ReadSource.Input F))
    (valid : ∀ r ∈ rows, IsBool r.2 ∧ (r.2 = 1 → r.1.Valid)) :
    activeReads (rows.map fun r => (ReadSource.receipt r.1,r.2)) =
      ((enabledInputs rows).map (fun d => d.request.header.length.toNat)).sum := by
  simp only [activeReads,enabledInputs,List.filter_map,List.map_map,Function.comp_def,ReadSource.receipt]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r mem
  obtain ⟨member,on⟩ := List.mem_filter.mp mem
  have localRow := (valid r member).2 (of_decide_eq_true on)
  exact (congrArg Address.toNat localRow.2.2.1).trans localRow.guest_length.symm

attribute [local irreducible] originalObserver

/-- Exact equality of the physically charged total and semantic observer sum, with its
physical width derived from the independent WRITE placement inventory. -/
theorem original_read_work (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    let work := CumulativeInstallation.readSource _ (eventDispatchSlot ctx) w
    activeReads work = eventWitnessReadBytes w ∧ activeReads work < 2^48 := by
  obtain ⟨ok,room,paid⟩ := originalObserver_valid w checked fit raw
  let obs := originalObserver w
  have valid := native_dispatch_input_facts obs ok room paid.effects
  let rows := guardedInputs Dispatch ((slot ctx.image ctx.source ctx.target _ 8).table (observed obs))
  have eqRows := read_rows rows valid
  have value : activeReads (CumulativeInstallation.readSource _ (eventDispatchSlot ctx) w) = physicalReadBytes obs := by
    unfold CumulativeInstallation.readSource
    rw [event_dispatch_rows]
    exact eqRows
  have eqObserver : physicalReadBytes obs = eventWitnessReadBytes w := by
    unfold obs originalObserver eventWitnessReadBytes
    rfl
  exact ⟨value.trans eqObserver,value.trans_lt (physicalReadBytes_capacity ok room paid).2⟩

/-- The native verifier enforces both arbitrary public cumulative ceilings on one tape,
including when a particular WRITE exceeds the chosen byte budget. -/
theorem cumulativeWitness_soundness (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ∃ events, ExecutionFacts ctx w.publicInput events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes := by
  let base := withEventCounter ctx
  let slot := eventDispatchSlot ctx
  let old := CumulativeInstallation.project base slot w
  have free := ProgramCounterInstallation.assembly_lookupFree (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events (endpoint_lookup_free ctx)
  have ok := CumulativeInstallation.project_constraints base slot w free checked
  have room := CumulativeInstallation.project_fit base slot w fit
  have paid := CumulativeInstallation.project_balance base slot w raw
  obtain ⟨events,facts,count,reads⟩ := eventWitness_soundness old ok room paid
  have same := (original_read_work old ok room paid).1
  have limit := CumulativeInstallation.project_read_bound base slot ctx.limits.readBytes w free checked fit raw
  exact ⟨events,facts,count,reads.trans_le (same ▸ limit)⟩

/-- A public 121-table statement reconstructs an event- and read-bounded endpoint execution. -/
theorem withCumulativeResources_soundness {header : SP1PublicIO F} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ events, ExecutionFacts ctx header events ∧ events.length ≤ ctx.limits.events ∧
      executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes := by
  obtain ⟨size,w,rfl,rfl,checked,raw⟩ := accepted
  exact cumulativeWitness_soundness w checked ((w.interactionsFit_iff .logUp).mp size) raw

/-- Exact residual resource obligations for that same event- and read-bounded execution. -/
theorem ExecutionFacts.readBounded_release_iff {header : SP1PublicIO F} {events : List ExecutionEvent}
    (facts : ExecutionFacts ctx header events) (count : events.length ≤ ctx.limits.events)
    (reads : executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events .readBytes ≤ ctx.limits.readBytes) :
    ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ↔
      ∀ k ∈ [ResourceKind.writeBytes,.allocatedHints,.liveHints,.liveHintBytes,.boundaryBytes],
        executionResources (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events k ≤ ctx.limits.ceiling k := by
  constructor
  · intro release k _
    exact (facts.release_iff_fits.mp release) k
  · intro residual
    apply (facts.counted_release_iff count).mpr
    intro k nEvents nTicks nRequests nOutput
    cases k <;> first | contradiction | exact reads | exact residual _ (by decide)

end SP1Clean.Export.NativeShard
