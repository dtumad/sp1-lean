import SP1Clean.Export.HintOccupancyNames
import SP1Clean.Proofs.Operations.HintOccupancyRows

/-! # Physical queue-peak roles in the allocation-bounded native verifier

The genuine allocation step occupies slot 114. The ticket and suffix ledgers are
fresh relative to every prior component and verifier interaction in the registry.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics HintNodeOccupancy HostResources

private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

/-- Original 123-table native verifier with the genuine allocation frontier already checked. -/
abbrev prior := withAllocationLimit ctx

private theorem allocator_registered : (prior ctx).tables[114]? = some WriteAllocation.stepComponent := by
  let final := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  change (((HostResources.assembly ctx).tables.set 109 _)[114]?) = _
  rw [List.getElem?_set_ne (by decide)]
  change ((((HostResources.base ctx).tables.set 106 _ ++ _).set 63 _)[114]?) = _
  rw [List.getElem?_set_ne (by decide),List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; decide),
    List.getElem?_set_ne (by decide)]
  change ((((SpatialReads.assembly ctx).tables.set 6 _ ++ _)[114]?)) = _
  rw [List.getElem?_append_left (by rw [List.length_set,SpatialReads.table_count]; decide),
    List.getElem?_set_ne (by decide),retained_at ctx (by decide) (by decide),NativeShard.tables_eq]
  have count : (observer ctx).tables.length = 117 := WriteObservationAssembly.table_count ctx.image ctx.source ctx.target final
  rw [List.getElem?_append_left (by omega)]
  exact (WriteObservationAssembly.allocation_slots ctx.image ctx.source ctx.target final).2

/-- The installed source of every unit suffix-obligation ticket. -/
def allocator : TableSlot (prior ctx).tables WriteAllocation.stepComponent := TableSlot.ofGetElem? (allocator_registered ctx)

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
