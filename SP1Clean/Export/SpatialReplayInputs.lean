module

public import SP1Clean.Export.SpatialReadProjection
public import SP1Clean.Export.NativeEventSoundness

/-! # CPU and Memory replay on the accepted spatial witness

Removing the opening table and the fixed commitment source leaves their respective
publication channels open. The twelve protocols used by CPU and HINT replay retain
their signed messages, multiplicities and occurrence bounds on this projection.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteProbe WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

/-- Removing the two public checkers retains each physical occurrence on every
channel registered below them, including the declaration provider. -/
theorem declarations_ledger (w : EnsembleWitness (NativeShard.assembly ctx)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (withDeclarations ctx).channels) :
    (declarationsOf w).interactionsWith ch = w.interactionsWith ch := by
  let commitment := CommitmentBoundary.checker (p := SP1Prime) ctx.commitments
  let resource := ResourceBoundary.checker (p := SP1Prime) ctx.limits ctx.source ctx.target
  let decl := withDeclarations ctx
  have member : ch ∈ decl.channels := registered
  have inner := commitment.project_interactions (resource.project w) ch
    (fun eq => commitment.channel_not_mem decl (eq ▸ member))
  have outer := resource.project_interactions w ch
    (fun eq => resource.channel_not_mem (commitment.install decl) (eq ▸ List.mem_append_left _ member))
  exact inner.trans outer

/-- The two public checks and the immutable declaration source preserve the complete
ordered ledger of each registered observer channel outside the commitment protocol. -/
theorem observer_ledger (w : EnsembleWitness (NativeShard.assembly ctx)) (ch : RawChannel SP1Field)
    (registered : ch ∈ (observer ctx).channels) (outside : ch ≠ CommitmentDeclaration.channel.toRaw) :
    (projectObserver (declarationsOf w)).interactionsWith ch = w.interactionsWith ch := by
  have fixed := (declarationLayout ctx).ledger_of_silent (declarationsOf w) ch (by
    intro c used
    obtain rfl := List.mem_singleton.mp used
    exact fun inside => outside (List.mem_singleton.mp inside))
  exact fixed.symm.trans (declarations_ledger ctx w ch registered)

private theorem replay_inputs_of_endpoint (w : EnsembleWitness (NativeShard.assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ∀ ch ∈ (NativeShard.assembly ctx).channels, ch ≠ versionChannel.toRaw →
      LogUpBalanced (w.interactionsWith ch)) : ReplayInputs (projectObserver (declarationsOf w)) := by
  apply native_replay_inputs_of_channels
  · exact (declarationLayout ctx).constraints (declarationsOf w) (observer_lookup_free ctx) checked
  intro ch used registered
  have separate := replayChannels_internal _ used
  have old : ch ∈ (NativeShard.assembly ctx).channels := List.mem_append_left _ (List.mem_append_left _ registered)
  change BalancedInteractions ((projectObserver (declarationsOf w)).interactionsWith ch)
  rw [observer_ledger ctx w ch registered separate.1]
  exact (Balance.logUp (F := SP1Field)).balancedInteractions_of_balanced _ (fit ch old) (raw ch old separate.2)

/-- The original CPU and HINT word tables have every replay input on the same checked
123-table witness, including the projected Byte providers, Memory and source checks. -/
theorem replay_inputs (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    ReplayInputs (projectObserver (declarationsOf (projectNative ctx w))) := by
  apply replay_inputs_of_endpoint ctx _ (projectNative_constraints ctx w checked) (projectNative_fit ctx w fit)
  intro ch old separate
  rw [projectNative_ledger ctx w ch old separate]
  exact raw ch (endpoint_registered ctx old)

/-- The spatial witness determines an exhaustive CPU walk and realized per-location
Memory histories for the same observer. Each history accounts for CPU, HINT and refresh rows. -/
theorem cpu_memory_replay (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    let obs := projectObserver (declarationsOf (projectNative ctx w))
    Nonempty (HostHintReadCPU.GroundingCarrier (cpuBoundary obs)) ∧ ∃ paths, RealizedMemoryReplay obs paths := by
  have inputs := replay_inputs ctx w checked fit raw
  exact ⟨inputs.grounding_carrier,inputs.realized_memory⟩

/-- An accepting public spatial statement supplies CPU and Memory replay on its actual
witness at the supplied header and table heights. -/
theorem replay_inputs_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ w : EnsembleWitness (withCumulativeResources ctx), w.publicInput = header ∧ w.heights = heights ∧
      w.Constraints ∧ w.InteractionsFit .logUp ∧ w.Balanced .logUp ∧
      ReplayInputs (projectObserver (declarationsOf (projectNative ctx w))) := by
  obtain ⟨w,publicInput,size,checked,fit,raw,_,oldChecked,oldFit,oldRaw,_⟩ := endpoint_of_statement ctx accepted
  exact ⟨w,publicInput,size,checked,fit,raw,replay_inputs_of_endpoint ctx _ oldChecked oldFit oldRaw⟩

end SP1Clean.Export.NativeShard.SpatialReads
