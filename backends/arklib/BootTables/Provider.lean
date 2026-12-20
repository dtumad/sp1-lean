module

public import CleanArkLib.Slots
public import SP1Clean.Export.BootGeometry

/-! # Boot providers at public table positions

The public image and budgets determine the offsets and dimensions. Each
provider proof supplies only the native component at its position and the
equivalence on a masked array with that capacity.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables
open Air.Flat Circuit Gadgets Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload SlotEnsemble CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

/-- Locate the cells using a public reference context. No private endpoints
enter the layout, and the caller supplies the check on the physical arrays. -/
@[expose] def publicProvider (c : BootClaim) (caps : Vector Nat 130) (pos : Nat) (cells : Array SP1Field)
    (check : Nat → List SP1Field → List (Array SP1Field) → Prop) : Prop :=
  let ctx := context c [] (c.boot [])
  Slots.Provider (blocks (assembly ctx) (capacities ctx caps)) pos cells check

theorem provider_matches (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (cells : SlotInput ctx caps SP1Field)
    (pos : Nat) (lt : pos < 130) (component : Component SP1Field)
    (found : (assembly ctx).tables[pos]? = some component)
    (check : Nat → List SP1Field → List (Array SP1Field) → Prop)
    (same : ∀ {width m : Nat} (input : TableSlots.Input width m SP1Field),
      (PrefixMask.circuit m).Spec input.1 → m = caps[pos] →
      (check m input.1.toList (input.2.toList.map Vector.toArray) ↔
        WitnessGeneration.Fits component ((TableSlots.opened input).map Vector.toArray))) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray pos
      (publicProvider c caps pos cells.toArray check) := by
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  obtain ⟨b, hit, comp⟩ := Option.map_eq_some_iff.mp found
  have cap : b.capacity = caps[pos] := by
    have eq := congrArg (fun ns => ns[pos]?) (blocks_capacities (assembly ctx) (capacities ctx caps))
    simp only [List.getElem?_map, hit, Option.map_some] at eq
    simpa [capacities, lt] using eq
  unfold publicProvider
  refine Slots.matches_provider _ _ _ _ _ _
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events) b hit ?_
  intro mask
  dsimp only
  simp only [comp]
  rw [b.rows_eq_opened _ mask]
  exact same _ mask cap

end SP1Clean.Export.BootTables
