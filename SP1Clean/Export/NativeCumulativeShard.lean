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
theorem dispatcher_at : (assembly ctx).tables[106]? = some dispatchComponent := by
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let prior := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target final
  have size : prior.tables.length = 98 := by
    rw [show prior.tables = _ from WriteSourceRegistry.tables_eq ..,List.length_mapIdx,WriteSourceRegistry.base_length]
  rw [tables_eq,observer_tables]
  change ((prior.tables ++ WriteObservationAssembly.tables ctx.source ctx.target) ++ [_])[106]? = _
  rw [List.getElem?_append_left (by rw [List.length_append,size]; change 106 < 98 + 19; decide)]
  rw [List.getElem?_append_right (by omega : prior.tables.length ≤ 106),size]
  rfl

private theorem dispatch_119 : (withEventCounter ctx).tables[106]? = some dispatchComponent := by
  have original := dispatcher_at ctx
  have enough := (List.getElem?_eq_some_iff.mp original).1
  change (((assembly ctx).tables.set 6 _ ++ [_])[106]?) = _
  rw [List.getElem?_append_left (by rwa [List.length_set]),List.getElem?_set_ne (by decide)]
  exact original

/-- The original guarded dispatcher after installing the Program event count. -/
def eventDispatchSlot : TableSlot (withEventCounter ctx).tables dispatchComponent :=
  TableSlot.ofGetElem? (dispatch_119 ctx)

/-- The shared resource accounting installation hosting the authenticated WRITE charge. -/
def withCumulativeResources : Ensemble F SP1PublicIO :=
  CumulativeInstallation.assembly (withEventCounter ctx) (eventDispatchSlot ctx) #v[ctx.limits.readBytes] (by decide)

/-- Addition and terminal rows are shared across the supported cumulative resources. -/
theorem withCumulativeResources_table_count : (withCumulativeResources ctx).tables.length = 121 := by
  rw [withCumulativeResources,CumulativeInstallation.table_count,withEventCounter_table_count]

end SP1Clean.Export.NativeShard
