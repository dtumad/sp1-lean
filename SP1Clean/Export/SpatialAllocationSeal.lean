import SP1Clean.Export.SpatialHostResourceSoundness
import SP1Clean.Proofs.Operations.HintAllocationSeal

/-! # Public allocation capacity at the original spatial queue seal

The public ceiling applies to newly allocated nodes. The singleton outgoing seal bounds
the absolute frontier by the public allowance plus the incoming queue length. This changes
one row in the same spatial registry and preserves every earlier ordered channel ledger.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics HostHintSnapshot
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

/-- The public natural allowance translated to the historical frontier's absolute origin. -/
def allocationLimit := ctx.source.host.io.hints.length + ctx.limits.allocatedHints

private theorem seal_registered : (assembly ctx).tables[109]? = some (Seal.component ctx.target.host.io.hints) := by
  let final := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  change ((((base ctx).tables.set 106 _ ++ _).set 63 _)[109]?) = _
  rw [List.getElem?_set_ne (by decide),List.getElem?_append_left (by rw [List.length_set,withEventCounter_count]; decide),List.getElem?_set_ne (by decide)]
  change ((((SpatialReads.assembly ctx).tables.set 6 _ ++ _)[109]?)) = _
  rw [List.getElem?_append_left (by rw [List.length_set,SpatialReads.table_count]; decide),List.getElem?_set_ne (by decide),
    retained_at ctx (by decide) (by decide),NativeShard.tables_eq]
  have count : (observer ctx).tables.length = 117 := WriteObservationAssembly.table_count ctx.image ctx.source ctx.target final
  rw [List.getElem?_append_left (by omega)]
  exact (WriteObservationAssembly.queue_slots ctx.image ctx.source ctx.target final).2

/-- The in-place singleton holding the committed outgoing queue state. -/
def sealSlot : TableSlot (assembly ctx).tables (Seal.component ctx.target.host.io.hints) :=
  TableSlot.ofGetElem? (seal_registered ctx)

/-- The outgoing queue component specialized to the public allocation limit. -/
abbrev allocationSeal := Seal.Allocations.component (p := SP1Prime) ctx.target.host.io.hints (allocationLimit ctx)

/-- The local comparison uses only the original registered queue and snapshot channels. -/
theorem seal_channels : (allocationSeal ctx).circuit.channels ⊆ (assembly ctx).channels :=
  (assembly ctx).tables_channels (Seal.component ctx.target.host.io.hints) (List.mem_of_getElem? (seal_registered ctx))

/-- The same 123 physical roles and public channels, with the allocation comparison in slot 109. -/
def withAllocationLimit : Ensemble F SP1PublicIO :=
  (assembly ctx).replaceComponent (sealSlot ctx) (allocationSeal ctx) rfl (seal_channels ctx)

theorem allocation_table_count : (withAllocationLimit ctx).tables.length = 123 :=
  (List.length_set ..).trans (table_count ctx)

theorem host_lookupFree : LookupFree (assembly ctx).tables := by
  rw [(appended ctx).tables]
  have free : LookupFree (base ctx).tables := ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)
  exact ((retained ctx).lookupFree ((CumulativeInstallation.retained (base ctx) (dispatchSlot ctx)).lookupFree free)).append
    (CumulativeInstallation.extra_lookupFree (base ctx) (limits ctx) (by decide))

private abbrev erasure := Seal.Allocations.strengthening (p := SP1Prime) ctx.target.host.io.hints (allocationLimit ctx)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- The very same physical slot after adding the local comparator. -/
def boundedSealSlot : TableSlot (withAllocationLimit ctx).tables (allocationSeal ctx) where
  index := ⟨(sealSlot ctx).index.val,by change _ < ((assembly ctx).tables.set _ _).length; rw [List.length_set]; exact (sealSlot ctx).index.isLt⟩
  component_eq := List.getElem_set_self _

/-- Project the comparison's private witness suffix, keeping every prior protocol and the public header. -/
def allocationObserver (w : EnsembleWitness (withAllocationLimit ctx)) : EnsembleWitness (assembly ctx) :=
  (sealSlot ctx).eraseStrengthening (after := allocationSeal ctx) rfl (seal_channels ctx) (host_lookupFree ctx) (erasure ctx) w

/-- Removing the allocation comparator preserves the complete signed ledger on every channel. -/
theorem allocationObserver_ledger (w : EnsembleWitness (withAllocationLimit ctx)) (ch : RawChannel F) :
    (allocationObserver ctx w).interactionsWith ch = w.interactionsWith ch :=
  (sealSlot ctx).eraseStrengthening_ledger (after := allocationSeal ctx) rfl (seal_channels ctx)
    (host_lookupFree ctx) (erasure ctx) w ch

/-- The original decoder receives the unchanged ten-cell input from the strengthened row. -/
theorem allocationObserver_seal (w : EnsembleWitness (withAllocationLimit ctx)) :
    ((sealSlot ctx).table (allocationObserver ctx w)).table =
      ((boundedSealSlot ctx).table w).table.map (·.extract 0 (size Seal.Inputs)) := by
  have same := (sealSlot ctx).eraseStrengthening_rows (after := allocationSeal ctx) rfl (seal_channels ctx) (host_lookupFree ctx) (erasure ctx) w (sealSlot ctx).index
  rw [(sealSlot ctx).component_eq] at same
  exact same

/-- All prior raw checks, complete signed ledgers and occurrence bounds hold on the projected observer. -/
theorem allocationObserver_valid (w : EnsembleWitness (withAllocationLimit ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (allocationObserver ctx w).Constraints ∧ (allocationObserver ctx w).InteractionsFit .logUp ∧
      (allocationObserver ctx w).Balanced .logUp :=
  (sealSlot ctx).eraseStrengthening_valid (after := allocationSeal ctx) rfl (seal_channels ctx) (host_lookupFree ctx)
    (erasure ctx) w .logUp checked fit raw

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
