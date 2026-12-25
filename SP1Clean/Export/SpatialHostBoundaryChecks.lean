module

public import SP1Clean.Export.SpatialExecutionBoundaryChecks
public import SP1Clean.Export.SpatialAllocationSeal

/-! # Execution and closed boundary assertions on the host resource verifiers -/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources

open Circuit Air.Flat Semantics Machine FormalModel.Shard

/-- Reconstructing the read observer preserves the ordered ledger of each native channel. -/
theorem readObserver_ledger (ctx : InstalledAssembly.Context) (w : EnsembleWitness (HostResources.assembly ctx)) (ch : RawChannel SP1Field)
    (native : ch ∈ (NativeShard.assembly ctx).channels) :
    (HostResources.readObserver ctx w).interactionsWith ch = w.interactionsWith ch := by
  have reg : ch ∈ (HostResources.base ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ native))
  exact (CumulativeInstallation.compile_prior (HostResources.base ctx) (dispatchSlot ctx) (HostResources.project ctx w)
    ctx.limits.readBytes ch reg).trans (HostResources.project_ledger ctx w ch reg)

/-- The same count and exact header meaning hold on arbitrary two-resource verifier witnesses. -/
theorem boundary_ledger_iff (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck)
    (w : EnsembleWitness (HostResources.assembly ctx)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx w.publicInput) := by
  rw [← readObserver_ledger ctx w _ (k.native_registered ctx),← HostResources.readObserver_header ctx w]
  exact k.ledger_iff ctx _

/-- Both checkers are funded on the native two-resource witness at the release execution's own header. -/
theorem boundary_funded (ctx : InstalledAssembly.Context) (k : ExecutionBoundaryCheck) {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (w : EnsembleWitness (HostResources.assembly ctx)) (header : w.publicInput = ctx.header) :
    CheckedLedger (w.interactionsWith (k.channel ctx)) k.sites := by
  obtain ⟨count,meaning⟩ := boundary_ledger_iff ctx k w
  have paid := meaning.mpr (header.symm ▸ k.canonical_spec ctx execution)
  exact ⟨count,paid.2,paid.1,Balance.logUp.balancedInteractions_of_balanced _ paid.1 paid.2⟩

/-- Arbitrary two-resource witnesses retain the four host and zero Memory assertion occurrences. -/
theorem closedBoundary_ledger_iff (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck)
    (w : EnsembleWitness (HostResources.assembly ctx)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx) := by
  rw [← readObserver_ledger ctx w _ (k.native_registered ctx)]
  exact k.ledger_iff ctx _

/-- The allocation seal also preserves each assertion's complete physical count and meaning. -/
theorem allocation_closedBoundary_ledger_iff (ctx : InstalledAssembly.Context) (k : ClosedBoundaryCheck)
    (w : EnsembleWitness (withAllocationLimit ctx)) :
    let xs := w.interactionsWith (k.channel ctx)
    xs.length = k.sites ∧ (((Balance.logUp (F := SP1Field)).fits xs.length ∧ LogUpBalanced xs) ↔ k.Spec ctx) := by
  rw [← allocationObserver_ledger ctx w (k.channel ctx)]
  exact closedBoundary_ledger_iff ctx k _

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
