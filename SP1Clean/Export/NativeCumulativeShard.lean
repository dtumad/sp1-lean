import SP1Clean.Export.CumulativeInstallation
import SP1Clean.Export.NativeEventSoundness
import SP1Clean.Export.NativeReadCapacity

/-! # The resource-accounted native shard

The existing public statement fixes the actual dispatcher at slot 106. The shared
addition table and verifier-owned terminal registry are installed after its 119 slots.
The first registry key encodes the independently advertised read-byte ceiling.
-/

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Soundness WriteEffects WriteObservationAssembly CumulativeBudget
private abbrev F := ZMod SP1Prime
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩

variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] WriteObservationAssembly.preprocessing WriteObservationAssembly.withCursors
  WriteObservationAssembly.assembly WriteSourceRegistry.withSources WriteSourceRegistry.base
  HostLocalCore.tables LocalCore.tables

/-- The genuine WRITE dispatcher in the original observation and declaration inventory. -/
theorem dispatcher_at : (assembly ctx).tables[106]? = some dispatchComponent :=
  (observer_component ctx 8 (by decide)).trans rfl

/-- The original guarded dispatcher after installing the Program event count. -/
def eventDispatchSlot : TableSlot (withEventCounter ctx).tables dispatchComponent :=
  ProgramCounterInstallation.retainedSlot (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events
    (TableSlot.ofGetElem? (dispatcher_at ctx)) (by change (6 : ℕ) ≠ 106; decide)

/-- The shared resource accounting installation hosting the authenticated WRITE charge. -/
def withCumulativeResources : Ensemble F SP1PublicIO :=
  CumulativeInstallation.assembly (withEventCounter ctx) (eventDispatchSlot ctx) #v[ctx.limits.readBytes] (by decide)

/-- Addition and terminal rows are shared across the supported cumulative resources. -/
theorem withCumulativeResources_table_count : (withCumulativeResources ctx).tables.length = 121 := by
  rw [withCumulativeResources,CumulativeInstallation.table_count,withEventCounter_table_count]

end SP1Clean.Export.NativeShard
