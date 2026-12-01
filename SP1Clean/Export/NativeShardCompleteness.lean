import SP1Clean.Export.HintOccupancyCompilation
import SP1Clean.Export.HintOccupancyCapstone
import SP1Clean.Export.SpatialTapeStatement

/-! # Constructive raw acceptance of the complete native shard

The allocation and hint-occupancy ensembles accept every release-encodable execution
in their installed capacity. Each theorem uses the heights of the witness built for
that execution, including every original, observer, fixed and padding row.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics FormalModel.Shard Machine HintNodeOccupancy
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

namespace HostResources

/-- Each bounded release execution constructs a 123-table raw witness that passes the
finite checker on its supplied event tape and canonical public header. -/
theorem complete {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (withAllocationLimit ctx), w.publicInput = ctx.header ∧ checkExecution ctx w events = true := by
  obtain ⟨w,funded,_⟩ := allocation_compiled_witness ctx execution preset
  have registry : (withAllocationLimit ctx).channels = (withCumulativeResources ctx).channels := channels_eq ctx
  have paid ch (registered : ch ∈ (withAllocationLimit ctx).channels) :=
    funded.channels ch (registered_funded ctx (registry ▸ registered))
  exact ⟨w,funded.header,(checkExecution_iff ctx w events).mpr
    ⟨(w.interactionsFit_iff .logUp).mpr (fun ch mem => (paid ch mem).1),
      funded.constraints,fun ch mem => (paid ch mem).2,execution.1.1.1.2⟩⟩

end HostResources

namespace HintPeaks

/-- All 125 tables satisfy the raw statement and every one of its 64 registered
channels balances and fits at the physical heights of the same generated witness. -/
theorem complete {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ heights, (assembly ctx).Statement .logUp ctx.header heights := by
  obtain ⟨w,funded,added⟩ := compiled_witness ctx execution preset
  have original : (prior ctx).channels = (withCumulativeResources ctx).channels := HostResources.channels_eq ctx
  have paid ch (registered : ch ∈ (assembly ctx).channels) :
      (Balance.logUp (F := F)).fits (w.interactionsWith ch).length ∧ LogUpBalanced (w.interactionsWith ch) := by
    change ch ∈ nodeTicket.toRaw :: channel.toRaw :: (prior ctx).channels at registered
    rcases List.mem_cons.mp registered with rfl | tail
    · exact added _ (by simp)
    rcases List.mem_cons.mp tail with rfl | previous
    · exact added _ (by simp)
    exact funded.channels ch (registered_funded ctx (original ▸ previous))
  exact ⟨w.heights,(w.interactionsFit_iff .logUp).mpr (fun ch mem => (paid ch mem).1),
    w,funded.header,rfl,funded.constraints,fun ch mem => (paid ch mem).2⟩

end HintPeaks
end SP1Clean.Export.NativeShard.SpatialReads
