module

public import SP1Clean.Export.SpatialWriteTape
import SP1Clean.Export.NativeCumulativeSoundness
import ToClean.Air.TableEvaluation

/-! # Event and read ceilings for the spatial execution

The Program provider and WRITE dispatcher keep their physical rows when the ordered
memory prefix is projected onto the native observer. The public counters therefore bound
each grounded CPU carrier and the read work on that very observer.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Channels Semantics Soundness WriteEffects WriteObservationAssembly HostHintReadCPU CumulativeBudget

local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
attribute [local instance 2000] FiniteField.instDecidableEq
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] WriteObservationAssembly.preprocessing WriteObservationAssembly.withCursors
  WriteObservationAssembly.assembly WriteSourceRegistry.withSources WriteSourceRegistry.base
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

private theorem table_rows_at {a b : List (Table SP1Field)} {i : ℕ} (ha : i < a.length) (hb : i < b.length)
    (same : (a.map Table.table)[i]? = (b.map Table.table)[i]?) : a[i].table = b[i].table := by
  simpa only [List.getElem?_map,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.map_some,
    Option.some.injEq] using same

/-- The spatial and native projections share every committed row beyond the three widened sources. -/
theorem retained_rows (w : EnsembleWitness (withCumulativeResources ctx)) (i : ℕ)
    (afterSource : 3 ≤ i) (inside : i < 118)
    (hn : i < (projectNative ctx w).tables.length) (hs : i < (projectSpatial ctx w).tables.length) :
    ((projectNative ctx w).tables[i]'hn).table = ((projectSpatial ctx w).tables[i]'hs).table := by
  have ord : i < (OrderedGaps.assembly ctx).tables.length := by rwa [OrderedGaps.table_count]
  have ho : i < (projectOrdered ctx w).tables.length := by rw [← EnsembleWitness.same_length]; exact ord
  exact (table_rows_at hn ho (OrderedGaps.erase_retained_arrays ctx (projectOrdered ctx w) i afterSource)).trans
    ((appended ctx).rows (projectSpatial ctx w) ⟨i,ord⟩)

/-- Every grounded carrier of the accepted observer fits the public event ceiling. Its
actual Program ROM funds every decoded fetch and supplies the counted multiplicities. -/
theorem carrier_event_bound (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) (c : GroundingCarrier (cpuBoundary (hostObserver ctx w))) :
    c.events.length ≤ ctx.limits.events := by
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx w checked fit raw
  have count := NativeShard.carrier_fetch_bound (hostObserver ctx w) ok room funded c
  have cells : (LocalCore.programTable (cpuCore (hostObserver ctx w))).table =
      ((programSlot ctx).table (projectSpatial ctx w)).table :=
    (NativeShard.program_rows (projectNative ctx w)).trans (retained_rows ctx w 6 (by decide) (by decide)
      (by rw [← EnsembleWitness.same_length,NativeShard.table_count]; decide)
      (by rw [← EnsembleWitness.same_length,table_count]; decide))
  have ledger := Table.interactionsWith_eq_of_rows _ _ programChannel.toRaw cells (by
    rw [LocalCore.programTable_component,(programSlot ctx).table_component])
  have free := ProgramCounterInstallation.assembly_lookupFree (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events
    (spatial_lookupFree ctx)
  have prior := CumulativeInstallation.project_constraints (withEventCounter ctx) (dispatchSlot ctx) w free checked
  have balance := CumulativeInstallation.project_balance (withEventCounter ctx) (dispatchSlot ctx) w raw
  rw [ledger] at count
  exact count.trans (ProgramCounterInstallation.project_program_budget _ _ _ _ prior balance)

/-- The same physical dispatcher that supplies the chronological WRITE tape also
supplies the exact active lengths constrained by the public read-byte terminal. -/
theorem physical_read_bytes_bound (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    physicalReadBytes (hostObserver ctx w) ≤ ctx.limits.readBytes := by
  let old := CumulativeInstallation.project (withEventCounter ctx) (dispatchSlot ctx) w
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx w checked fit raw
  have cells : ((slot ctx.image ctx.source ctx.target _ 8).table (observed (hostObserver ctx w))).table =
      ((dispatchSlot ctx).table old).table := (NativeShard.observer_dispatch_arrays (projectNative ctx w)).trans
    ((retained_rows ctx w 106 (by decide) (by decide)
      (by rw [← EnsembleWitness.same_length,NativeShard.table_count]; decide)
      (by rw [← EnsembleWitness.same_length,table_count]; decide)).trans (ProgramCounterInstallation.project_rows
      (assembly ctx) ctx.image (programSlot ctx) old ⟨106,by rw [table_count]; decide⟩))
  have rows : CumulativeInstallation.sourceRows _ (dispatchSlot ctx) old =
      guardedInputs Dispatch ((slot ctx.image ctx.source ctx.target _ 8).table (observed (hostObserver ctx w))) := by
    unfold CumulativeInstallation.sourceRows guardedInputs
    simp only [Table.environment,valueFromOffset_fromArray,cells]
  have amount : activeReads (CumulativeInstallation.readSource _ (dispatchSlot ctx) old) =
      physicalReadBytes (hostObserver ctx w) := by
    unfold CumulativeInstallation.readSource
    rw [rows]
    exact NativeShard.read_rows _ (native_dispatch_input_facts _ ok room funded)
  exact amount ▸ read_bound ctx w checked fit raw

end SP1Clean.Export.NativeShard.SpatialReads
