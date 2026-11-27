import SP1Clean.Export.SpatialExecutionBoundaryChecks
import SP1Clean.Export.SpatialHostResourceProjection

/-! # Source and Sail assertions on the joint read and write resource verifier -/

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources

open Circuit Air.Flat Semantics Machine FormalModel.Shard

private abbrev F := ZMod SP1Prime

/-- The same count and exact header meaning hold on arbitrary two-resource verifier witnesses. -/
theorem boundary_ledger_iff (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck)
    (w : EnsembleWitness (HostResources.assembly ctx)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := F)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx w.publicInput) := by
  have reg : k.channel ctx ∈ (HostResources.base ctx).channels :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (k.native_registered ctx)))
  have projected := CumulativeInstallation.compile_prior (HostResources.base ctx) (dispatchSlot ctx) (HostResources.project ctx w)
    ctx.limits.readBytes (k.channel ctx) reg
  have same : (HostResources.readObserver ctx w).interactionsWith (k.channel ctx) = _ :=
    projected.trans (HostResources.project_ledger ctx w _ reg)
  rw [← same,← HostResources.readObserver_header ctx w]
  exact k.ledger_iff ctx _

/-- Both checkers are funded on the native two-resource witness at the release execution's own header. -/
theorem boundary_funded (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (w : EnsembleWitness (HostResources.assembly ctx)) (header : w.publicInput = ctx.header) :
    CheckedLedger (w.interactionsWith (k.channel ctx)) k.sites := by
  obtain ⟨count,meaning⟩ := boundary_ledger_iff ctx k w
  have paid := meaning.mpr (header.symm ▸ k.canonical_spec ctx execution)
  exact ⟨count,paid.2,paid.1,Balance.logUp.balancedInteractions_of_balanced _ paid.1 paid.2⟩

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
