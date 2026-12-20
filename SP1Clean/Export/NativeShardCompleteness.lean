module

public import SP1Clean.Export.HintOccupancyCompilation
import SP1Clean.Export.HintOccupancyCapstone
public import SP1Clean.Export.HintOccupancyStatement
public import SP1Clean.Export.SparseSpatialCells

/-! # Constructive raw acceptance of the complete native shard

The allocation and hint-occupancy ensembles accept every release-encodable execution
in their installed capacity. Each theorem uses the heights of the witness built for
that execution, including every original, observer, fixed and padding row.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics FormalModel.Shard Machine HintNodeOccupancy
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly withCumulativeResources

private theorem allocation_channels : (HostResources.withAllocationLimit ctx).channels =
    (withCumulativeResources ctx).channels := by
  unfold HostResources.withAllocationLimit
  change (HostResources.assembly ctx).channels = _
  exact HostResources.channels_eq ctx

private theorem peak_channels : (HintPeaks.assembly ctx).channels =
    nodeTicket.toRaw :: channel.toRaw :: (HostResources.withAllocationLimit ctx).channels := rfl

attribute [local irreducible] HostResources.withAllocationLimit HintPeaks.assembly fundedChannels

namespace HostResources

/-- The finite compiler returns the 123-table witness accepted on the supplied tape at its
canonical public header. Every registered channel is funded on those exact physical rows. -/
theorem complete {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (withAllocationLimit ctx), TraceGen.SparseTape.compileAllocation? ctx events = some w ∧
      w.publicInput = ctx.header ∧ checkExecution ctx w events = true := by
  obtain ⟨w,emitted,funded,_⟩ := TraceGen.SparseTape.compileAllocation?_of_statement execution preset
  have paid (ch : RawChannel SP1Field) (registered : ch ∈ (withAllocationLimit ctx).channels) :
      (Balance.logUp (F := SP1Field)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch) := by
    rw [allocation_channels] at registered
    exact funded.channels ch (registered_funded ctx registered)
  exact ⟨w,emitted,funded.header,(checkExecution_iff ctx w events).mpr
    ⟨(w.interactionsFit_iff .logUp).mpr (fun ch mem => (paid ch mem).1),
      funded.constraints,fun ch mem => (paid ch mem).2,execution.1.1.1.2⟩⟩

end HostResources

namespace HintPeaks

/-- The finite compiler returns the 125-table witness accepted on the supplied tape. All 64
registered channels balance and fit at the physical heights of that same witness. -/
theorem complete {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (assembly ctx), TraceGen.SparseTape.compileHintPeaks? ctx events = some w ∧
      w.publicInput = ctx.header ∧ checkExecution ctx w events = true := by
  obtain ⟨w,emitted,funded,added⟩ := compiled_witness ctx execution preset
  have paid (ch : RawChannel SP1Field) (registered : ch ∈ (assembly ctx).channels) :
      (Balance.logUp (F := SP1Field)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch) := by
    rw [peak_channels] at registered
    rcases List.mem_cons.mp registered with rfl | tail
    · exact added _ List.mem_cons_self
    rcases List.mem_cons.mp tail with rfl | previous
    · exact added _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [allocation_channels] at previous
    exact funded.channels ch (registered_funded ctx previous)
  exact ⟨w,emitted,funded.header,(checkExecution_iff ctx w events).mpr
    ⟨(w.interactionsFit_iff .logUp).mpr (fun ch mem => (paid ch mem).1),
      funded.constraints,fun ch mem => (paid ch mem).2,execution.1.1.1.2⟩⟩

end HintPeaks
end SP1Clean.Export.NativeShard.SpatialReads
