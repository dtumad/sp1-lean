module

public import SP1Clean.Export.HintOccupancyProjection
public import SP1Clean.Export.SpatialTapeStatement

/-! # Verifying a supplied event tape with the live HINT peaks

All 125 tables contribute their constraints and interactions to the raw verifier. Its projection
onto the allocation ensemble supplies the ECALL rows for checking the exact execution labels.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics Machine
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.withAllocationLimit assembly

/-- The complete lookup inventory of the 125-table verifier. -/
@[expose] def description : EnsembleCheck (assembly ctx) := .ofLookupFree (lookupFree ctx)

/-- Check every table and registered ledger, and match the supplied labels to the ECALL rows. -/
@[expose] def checkExecution (w : EnsembleWitness (assembly ctx)) (events : List ExecutionEvent) : Bool :=
  (description ctx).checkWitness w && HostResources.checkTape ctx (project ctx w) events

/-- A candidate passes precisely when its own rows satisfy the raw AIR at its physical heights
and the supplied tape executes between the complete endpoints. -/
theorem checkExecution_iff (w : EnsembleWitness (assembly ctx)) (events : List ExecutionEvent) :
    checkExecution ctx w events = true ↔
      (assembly ctx).interactionsFit .logUp w.heights ∧ w.Constraints ∧ w.Balanced .logUp ∧
      ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events ctx.target.realize := by
  rw [checkExecution, Bool.and_eq_true, EnsembleCheck.checkWitness_iff]
  constructor
  · rintro ⟨⟨fit, checked, raw⟩, tape⟩
    obtain ⟨ok, room, paid⟩ := project_valid ctx w checked (w.interactionsFit_of_heights fit) raw
    exact ⟨fit, checked, raw, (HostResources.checkTape_iff ctx _ ok room paid events).mp tape⟩
  · rintro ⟨fit, checked, raw, path⟩
    obtain ⟨ok, room, paid⟩ := project_valid ctx w checked (w.interactionsFit_of_heights fit) raw
    exact ⟨⟨fit, checked, raw⟩, (HostResources.checkTape_iff ctx _ ok room paid events).mpr path⟩

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
