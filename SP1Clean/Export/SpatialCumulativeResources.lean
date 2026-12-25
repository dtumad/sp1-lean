module

public import SP1Clean.Export.SpatialReadInstallation
import SP1Clean.Export.NativeCumulativeShard
public import SP1Clean.Export.CumulativeCompilation

/-! # Shared resource charges on the spatial WRITE shard

The dispatcher used by the read observer publishes its actual length and clock in
the same inventory as the sparse RAM openings and the ROM event counter. Projection
recovers the complete registered ledgers of the spatial shard, including their padding.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness WriteEffects
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
variable (ctx : InstalledAssembly.Context)

/-- The index of the original dispatcher is preserved by both spatial reads and event accounting. -/
@[expose] def dispatchSlot : TableSlot (withEventCounter ctx).tables dispatchComponent :=
  TableSlot.ofGetElem? (i := 106) (by
    rw [event_retains ctx (by decide) (by decide),
      retained_at ctx (by decide) (by decide), NativeShard.dispatcher_at])

/-- The spatial native verifier with an authenticated event count and the shared read-byte accounting tables. -/
@[expose] def withCumulativeResources : Ensemble SP1Field SP1PublicIO :=
  CumulativeInstallation.assembly (withEventCounter ctx) (dispatchSlot ctx) #v[ctx.limits.readBytes] (by decide)

/-- The common registry has the 121 spatial event-counted tables and two resource tables. -/
theorem withCumulativeResources_count : (withCumulativeResources ctx).tables.length = 123 := by
  rw [withCumulativeResources,CumulativeInstallation.table_count,withEventCounter_count]

/-- Attach the shared resource rows to this particular spatial event-counted witness. -/
@[expose] def accountReads {ctx : InstalledAssembly.Context} (base : EnsembleWitness (withEventCounter ctx)) : EnsembleWitness (withCumulativeResources ctx) :=
  CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) base ctx.limits.readBytes

/-- Shared read accounting keeps every event-counted role except its own dispatcher. -/
@[expose] def resourceSlot {c : Component SP1Field} (old : TableSlot (withEventCounter ctx).tables c)
    (other : old.index.val ≠ (dispatchSlot ctx).index.val) : TableSlot (withCumulativeResources ctx).tables c :=
  let kept := CumulativeInstallation.markedOther (withEventCounter ctx) (dispatchSlot ctx) old other.symm
  let layout := CumulativeInstallation.appended (withEventCounter ctx) (dispatchSlot ctx) #v[ctx.limits.readBytes] (by decide)
  layout.prefixSlot kept

/-- Both counter decorations preserve every other installed spatial component at its original index. -/
theorem resource_component_at (i : ℕ) (inside : i < 120) (rom : i ≠ 6) (dispatcher : i ≠ 106) :
    (withCumulativeResources ctx).tables[i]? = (assembly ctx).tables[i]? := by
  let old := TableSlot.ofIndex (withEventCounter ctx).tables ⟨i, by rw [withEventCounter_count]; omega⟩
  exact (resourceSlot ctx old dispatcher).lookup.trans (old.lookup.symm.trans (event_retains ctx inside rom))

/-- The untouched-memory opening at its actual position after both resource installations. -/
@[expose] def openingSlot : TableSlot (withCumulativeResources ctx).tables (WriteProbe.QuietOpening.component ctx.source.sail.memory) := by
  apply TableSlot.ofGetElem? (i := 118)
  rw [resource_component_at ctx 118 (by decide) (by decide) (by decide),(appended ctx).tables,
    List.getElem?_append_right (by rw [OrderedGaps.table_count]),OrderedGaps.table_count]
  rfl

/-- Acceptance of the common physical witness enforces the public read-byte ceiling on
the sum of lengths of its active WRITE dispatcher rows. -/
theorem read_bound (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    let base := withEventCounter ctx
    let slot := dispatchSlot ctx
    CumulativeBudget.activeReads (CumulativeInstallation.readSource base slot
      (CumulativeInstallation.project base slot w)) ≤ ctx.limits.readBytes :=
  CumulativeInstallation.project_read_bound _ _ _ w
    (ProgramCounterInstallation.assembly_lookupFree _ _ _ _ (spatial_lookupFree ctx)) checked fit raw

/-- Each previously registered physical ledger is preserved on projection, with the same
sequence of interactions and multiplicities. -/
theorem cumulative_ledger (w : EnsembleWitness (withCumulativeResources ctx))
    (ch : RawChannel SP1Field) (registered : ch ∈ (withEventCounter ctx).channels) :
    (CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w).interactionsWith ch =
      w.interactionsWith ch :=
  CumulativeInstallation.project_ledger _ _ w ch registered

end SP1Clean.Export.NativeShard.SpatialReads
