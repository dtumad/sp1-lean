module

public import SP1Clean.Export.HintOccupancyNames
public import SP1Clean.Proofs.Operations.HintOccupancyRows

/-! # Physical queue-peak roles in the allocation-bounded native verifier

The genuine allocation step occupies slot 114. The ticket and suffix ledgers are
fresh relative to every prior component and verifier interaction in the registry.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics HintNodeOccupancy HostResources

variable (ctx : InstalledAssembly.Context)

/-- Original 123-table native verifier with the genuine allocation frontier already checked. -/
abbrev prior := withAllocationLimit ctx

private theorem allocator_registered : (prior ctx).tables[114]? = some WriteAllocation.stepComponent := by
  rw [allocation_retains ctx (by decide), retains_spatial ctx (by decide) (by decide) (by decide) (by decide),
    retained_at ctx (by decide) (by decide)]
  exact (NativeShard.observer_component ctx 16 (by decide)).trans rfl

/-- The installed source of every unit suffix-obligation ticket. -/
@[expose] def allocator : TableSlot (prior ctx).tables WriteAllocation.stepComponent := TableSlot.ofGetElem? (i := 114) (by exact allocator_registered ctx)

/-- The base registry has no previous channel bearing either new name. -/
theorem channel_names_fresh :
    (nodeTicket (p := SP1Prime)).name ∉ (prior ctx).channels.map (·.name) ∧
      (channel (p := SP1Prime)).name ∉ (prior ctx).channels.map (·.name) :=
  ⟨absent_channels ctx .ticket,absent_channels ctx .lookup⟩

/-- Neither new physical role shadows a table already installed in the native verifier. -/
theorem table_names_fresh :
    (source (p := SP1Prime) ctx.source.host.io.hints).circuit.name ∉ (prior ctx).tables.map (·.circuit.name) ∧
      (stepComponent (p := SP1Prime) ctx.limits).circuit.name ∉ (prior ctx).tables.map (·.circuit.name) :=
  ⟨absent_tables ctx .fixed,absent_tables ctx .fresh⟩

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
