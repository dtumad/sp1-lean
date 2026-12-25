module

public import SP1Clean.Export.SpatialHostResourceSoundness
public import SP1Clean.Proofs.Operations.HintAllocationSeal

/-! # Public allocation capacity at the original spatial queue seal

The public ceiling applies to newly allocated nodes. The singleton outgoing seal bounds
the absolute frontier by the public allowance plus the incoming queue length. This changes
one row in the same spatial registry and preserves every earlier ordered channel ledger.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics HostHintSnapshot
variable (ctx : InstalledAssembly.Context)

/-- The public natural allowance translated to the historical frontier's absolute origin. -/
@[expose] def allocationLimit := ctx.source.host.io.hints.length + ctx.limits.allocatedHints

private theorem seal_registered : (assembly ctx).tables[109]? = some (Seal.component ctx.target.host.io.hints) := by
  rw [retains_spatial ctx (by decide) (by decide) (by decide) (by decide),
    retained_at ctx (by decide) (by decide)]
  exact (NativeShard.observer_component ctx 11 (by decide)).trans rfl

/-- The in-place singleton holding the committed outgoing queue state. -/
@[expose] def sealSlot : TableSlot (assembly ctx).tables (Seal.component ctx.target.host.io.hints) :=
  TableSlot.ofGetElem? (i := 109) (by exact seal_registered ctx)

/-- The outgoing queue component specialized to the public allocation limit. -/
abbrev allocationSeal := Seal.Allocations.component (p := SP1Prime) ctx.target.host.io.hints (allocationLimit ctx)

/-- The local comparison uses only the original registered queue and snapshot channels. -/
theorem seal_channels : (allocationSeal ctx).circuit.channels ⊆ (assembly ctx).channels :=
  (assembly ctx).tables_channels (Seal.component ctx.target.host.io.hints) (List.mem_of_getElem? (seal_registered ctx))

/-- The same 123 physical roles and public channels, with the allocation comparison in slot 109. -/
@[expose] def withAllocationLimit : Ensemble SP1Field SP1PublicIO :=
  (assembly ctx).replaceComponent (sealSlot ctx) (allocationSeal ctx) rfl (seal_channels ctx)

/-- Widening the queue seal leaves its key and the whole name registry unchanged. -/
theorem allocation_names :
    (withAllocationLimit ctx).tables.map (·.circuit.name) = (assembly ctx).tables.map (·.circuit.name) :=
  (sealSlot ctx).set_names (allocationSeal ctx) rfl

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
@[expose] def boundedSealSlot : TableSlot (withAllocationLimit ctx).tables (allocationSeal ctx) :=
  (sealSlot ctx).setSelf (allocationSeal ctx)

/-- Bounding allocations only widens the outgoing queue seal. -/
theorem allocation_retains {i : ℕ} (other : i ≠ 109) :
    (withAllocationLimit ctx).tables[i]? = (assembly ctx).tables[i]? :=
  List.getElem?_set_ne (l := (assembly ctx).tables) (a := allocationSeal ctx) other.symm

/-- Project the comparison's private witness suffix, keeping every prior protocol and the public header. -/
def allocationObserver (w : EnsembleWitness (withAllocationLimit ctx)) : EnsembleWitness (assembly ctx) :=
  (sealSlot ctx).eraseStrengthening (after := allocationSeal ctx) rfl (seal_channels ctx) (host_lookupFree ctx) (erasure ctx) w

theorem allocationObserver_header (w : EnsembleWitness (withAllocationLimit ctx)) :
    (allocationObserver ctx w).publicInput = w.publicInput := by rfl

/-- Removing the allocation comparator preserves the complete signed ledger on every channel. -/
theorem allocationObserver_ledger (w : EnsembleWitness (withAllocationLimit ctx)) (ch : RawChannel SP1Field) :
    (allocationObserver ctx w).interactionsWith ch = w.interactionsWith ch :=
  (sealSlot ctx).eraseStrengthening_ledger (after := allocationSeal ctx) rfl (seal_channels ctx)
    (host_lookupFree ctx) (erasure ctx) w ch

/-- Projection clips only the strengthened outgoing seal. Every other physical component
retains its full width and its original row arrays. -/
theorem allocationObserver_rows (w : EnsembleWitness (withAllocationLimit ctx)) (i : Fin (assembly ctx).tables.length)
    (other : (sealSlot ctx).index.val ≠ i.val) :
    ((allocationObserver ctx w).tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? := by
  have original := (sealSlot ctx).eraseStrengthening_rows (after := allocationSeal ctx) rfl (seal_channels ctx)
    (host_lookupFree ctx) (erasure ctx) w i
  have oldBound : i.val < (allocationObserver ctx w).tables.length := (allocationObserver ctx w).same_length ▸ i.isLt
  have bound : i.val < (withAllocationLimit ctx).tables.length := by
    change _ < ((assembly ctx).tables.set _ _).length
    rw [List.length_set]
    exact i.isLt
  have physical : i.val < w.tables.length := w.same_length ▸ bound
  let t := w.tables[i.val]'physical
  let oldSlot : TableSlot (assembly ctx).tables (assembly ctx).tables[i.val] := ⟨i,rfl⟩
  let newSlot := oldSlot.setOther (sealSlot ctx).index.val (allocationSeal ctx) other
  have role : t.component = (assembly ctx).tables[i.val] := newSlot.table_component w
  have unchanged : t.table.map (·.extract 0 (assembly ctx).tables[i.val].width) = t.table := by
    calc
      _ = t.table.map id := by
        apply List.map_congr_left
        intro row used
        rw [← role,← t.uniform_width row used,Array.extract_size]
        rfl
      _ = _ := List.map_id _
  simp only [List.getElem?_map,List.getElem?_eq_getElem oldBound,List.getElem?_eq_getElem physical,Option.map_some]
  exact congrArg some (original.trans unchanged)

/-- The combined allocation and read observers retain every event-counter prefix array
outside the strengthened seal, including padding and repeated occurrences. -/
theorem allocation_read_rows (w : EnsembleWitness (withAllocationLimit ctx)) (i : Fin 121)
    (other : (sealSlot ctx).index.val ≠ i.val) :
    ((readObserver ctx (allocationObserver ctx w)).tables[i.val]'(by
      rw [← EnsembleWitness.same_length,withCumulativeResources_count]; omega)).table =
      (w.tables[i.val]'(by rw [← w.same_length,allocation_table_count]; omega)).table := by
  let prior := allocationObserver ctx w
  let read := readObserver ctx prior
  have cells : (read.tables.map Table.table)[i.val]? = (w.tables.map Table.table)[i.val]? :=
    (readObserver_rows ctx prior ⟨i.val,by rw [withEventCounter_count]; exact i.isLt⟩).trans
      (allocationObserver_rows ctx w ⟨i.val,by rw [table_count]; omega⟩ other)
  have a : i.val < read.tables.length := by rw [← read.same_length,withCumulativeResources_count]; omega
  have b : i.val < w.tables.length := by rw [← w.same_length,allocation_table_count]; omega
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
    Option.map_some,Option.map_some] at cells
  exact Option.some.inj cells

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
