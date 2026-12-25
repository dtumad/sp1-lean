module

public import SP1Clean.Export.BootSlots

/-! # Opening occupied boot rows

Every packed assignment determines a raw submission, even before verification.
The verifier also checks the header and the prefix flags discarded by the projection.
No execution or compiler call occurs during this conversion.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Air.Flat Semantics Machine FormalModel
open NativeShard.SpatialReads.Payload
attribute [local irreducible] assembly

variable {c : BootClaim} {caps : Vector Nat 130}

/-- Drop only the vacant suffix in a valid packed assignment. Derive heights
from its physical lists so that the projection is total on arbitrary cells. -/
@[expose] def SlotWitness.physical (w : SlotWitness c caps) : PhysicalWitness c :=
  let ctx := context c w.hints w.target
  let ens := assembly ctx
  let hs := capacities ctx caps
  let env := Environment.fromArray w.installed.toArray (.empty _)
  let rows := SlotEnsemble.rows ens hs env
  let heights : Vector Nat ens.tables.length := ⟨(rows.map List.length).toArray, by
    have len := congrArg List.length (SlotEnsemble.blocks_components ens hs)
    simpa only [rows, SlotEnsemble.rows, List.size_toArray, List.length_map] using len⟩
  ⟨w.hints, w.endpoint, heights, rows⟩

private theorem SlotWitness.heights (w : SlotWitness c caps) :
    w.physical.heights.toList = w.physical.tables.map List.length := by
  let xs := w.physical.tables.map List.length
  change xs.toArray.toList = xs
  exact List.toList_toArray

/-- These are the only checks lost by forgetting the padded representation. -/
@[expose] def SlotWitness.Frame (w : SlotWitness c caps) : Prop :=
  let ctx := context c w.hints w.target
  let env := Environment.fromArray w.installed.toArray (.empty _)
  SlotEnsemble.header SP1PublicIO env = ctx.header ∧
    ∀ b ∈ SlotEnsemble.blocks (assembly ctx) (capacities ctx caps),
      (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)

/-- In particular, prefix holes cannot disappear by compacting the submission. -/
theorem SlotWitness.check_iff_physical (w : SlotWitness c caps) :
    w.check = true ↔ w.Frame ∧ w.physical.check = true := by
  rw [SlotWitness.check, Bool.and_eq_true, decide_eq_true_eq, ProvableType.toElements_inj_iff]
  rw [PhysicalWitness.check, Bool.and_eq_true, decide_eq_true_eq, w.heights, and_iff_right rfl]
  simp only [SlotWitness.Frame, SlotEnsemble.checkWith, Bool.and_eq_true, List.all_eq_true,
    SlotEnsemble.checkMask_iff, and_assoc]
  refine and_congr_right fun same => and_congr_right fun _ => ?_
  rw [same]
  rfl

/-- Opening an honest packing preserves every original array in its original order. -/
theorem OpenedWitness.toSlots_physical (w : OpenedWitness c)
    (fit : SlotEnsemble.Fits w.rows (capacities (context c w.hints (w.endpoint.snapshot c)) caps)) :
    (w.toSlots caps fit).physical = w.physical := by
  let ctx := context c w.hints (w.endpoint.snapshot c)
  obtain ⟨_, same, _⟩ := SlotEnsemble.opens_assignment w.rows (capacities ctx caps) fit
  have columns := (w.toSlots caps fit).heights.trans (congrArg (List.map List.length) same)
  have shape : (w.toSlots caps fit).physical.heights.toList = (EnsembleWiring.heights w.rows).toList := by
    simpa only [EnsembleWiring.heights, EnsembleWitness.heights, Vector.toList_mk,
      List.map_map, Function.comp_def] using columns
  exact congrArg₂ (PhysicalWitness.mk w.hints w.endpoint) (Vector.toList_inj.mp shape) same

end SP1Clean.Export.BootExecution
