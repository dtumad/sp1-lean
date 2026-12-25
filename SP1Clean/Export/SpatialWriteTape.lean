module

public import SP1Clean.Export.SpatialReplayInputs
public import SP1Clean.Export.WriteRealizedTranscript

/-! # Chronological WRITE effects on the accepted spatial observer

The original host tables retain every internal effect ledger when the spatial decorators
are erased. Their actual rows determine the ordered calls, persistent hints, occupied
guest lanes, public streams and hook replies. The two external supplies are commitment
declarations and WRITE versions.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness WriteProbe WriteEffects WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

/-- The same physical observer under the spatial read, event, and resource tables. -/
abbrev hostObserver (w : EnsembleWitness (withCumulativeResources ctx)) :=
  projectObserver (declarationsOf (projectNative ctx w))

private theorem endpoint_effects (w : EnsembleWitness (NativeShard.assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ∀ ch ∈ (NativeShard.assembly ctx).channels, ch ≠ versionChannel.toRaw →
      LogUpBalanced (w.interactionsWith ch)) :
    let obs := projectObserver (declarationsOf w)
    obs.Constraints ∧ obs.InteractionsFit .logUp ∧ ExternalSourcesOpen obs := by
  let declarations := declarationsOf w
  have room : declarations.InteractionsFit .logUp := (CommitmentBoundary.checker ctx.commitments).project_fit
    ((ResourceBoundary.checker ctx.limits ctx.source ctx.target).project_fit fit)
  refine ⟨(declarationLayout ctx).constraints declarations (observer_lookup_free ctx) checked,
    projectObserver_fit declarations room,?_⟩
  intro ch registered declaration version
  have member : ch ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _ (List.mem_append_left _ registered)
  change LogUpBalanced ((projectObserver (declarationsOf w)).interactionsWith ch)
  rw [observer_ledger ctx w ch registered declaration]
  exact raw ch member version

/-- Erasure preserves all host-table constraints, every channel's occurrence bound and
all signed ledgers outside the two external publication protocols. -/
theorem host_observer_funded (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (hostObserver ctx w).Constraints ∧ (hostObserver ctx w).InteractionsFit .logUp ∧
      ExternalSourcesOpen (hostObserver ctx w) := by
  apply endpoint_effects ctx _ (projectNative_constraints ctx w checked) (projectNative_fit ctx w fit)
  intro ch registered separate
  rw [projectNative_ledger ctx w ch registered separate]
  exact raw ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ registered)))))

/-- Physical spatial acceptance recovers every byte lane and a unique persistent store
with one exhaustive, chronological dispatcher tape, including ignored and empty writes. -/
theorem observed_write_tape (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    let obs := hostObserver ctx w
    DispatchReadCoverage obs ∧ ∃! store, PersistentQueue obs store ∧ ∃ rows, ObservedWriteTape obs store rows := by
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx w checked fit raw
  exact ⟨native_dispatch_read_coverage _ ok room funded,native_observed_write_tape _ ok room funded⟩

/-- An accepted public statement recovers the actual chronological host tape, persistent
store and complete physical read coverage at the supplied header and table heights. -/
theorem observed_write_tape_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = header ∧ w.heights = heights ∧
      w.Constraints ∧ w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧
      let obs := hostObserver ctx w
      DispatchReadCoverage obs ∧ ∃! store, PersistentQueue obs store ∧ ∃ rows, ObservedWriteTape obs store rows := by
  obtain ⟨size,w,input,shape,checked,raw⟩ := accepted
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  exact ⟨w,input,shape,checked,fit,raw,observed_write_tape ctx w checked fit raw⟩

/-- Identifying the physically issued reads on a given realized path fixes the entire
host transcript of that spatial witness, including the three output streams. -/
theorem realized_write_tape_of_receipts (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) (paths : MemoryPaths)
    (authentic : ReceiptsAuthentic (hostObserver ctx w) paths) :
    let obs := hostObserver ctx w
    ∃! store, PersistentQueue obs store ∧ ∃ rows, ObservedWriteTape obs store rows ∧
      (∀ d ∈ rows, RealizedWriteInput paths ctx.image ctx.source ctx.target store d) ∧
      let streams := WriteStreams.fromEndpoints ctx.source.host ctx.target.host
      paths.output? ctx.image ctx.source .stdout rows = some streams.stdout ∧
        paths.output? ctx.image ctx.source .stderr rows = some streams.stderr ∧
        paths.output? ctx.image ctx.source .publicValues rows = some streams.publicOutput := by
  obtain ⟨coverage,store,⟨persistent,rows,tape⟩,unique⟩ := observed_write_tape ctx w checked fit raw
  refine ⟨store,⟨persistent,rows,tape,tape.realized coverage authentic⟩,?_⟩
  rintro other ⟨stored,rows,otherTape,_⟩
  exact unique other ⟨stored,rows,otherTape⟩

end SP1Clean.Export.NativeShard.SpatialReads
