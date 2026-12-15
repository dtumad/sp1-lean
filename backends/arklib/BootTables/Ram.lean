import CleanArkLib.Slots
import SP1Clean.Export.BootRamCells
import SP1Clean.Export.BootGeometry
import SP1Clean.Export.BootHintSource

/-! # RAM provider columns at public offsets

The sparse edit relation uses the public slot capacity. Here it replaces
the entire fixed component check on the original assembly's final RAM block.
The surrounding ensemble still checks all interactions on the same cells.
-/

namespace SP1Clean.Export.BootTables.Ram
open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload FinalMemoryChange SlotEnsemble
open CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq
private abbrev F := ZMod SP1Prime

/-- The final RAM provider follows the fixed physical registry. -/
def position := WriteMixedFixedResources.position (.final true)

private def block? (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :=
  (blocks (assembly ctx) (capacities ctx caps))[position]?

private theorem registered (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    ∃ b, block? ctx caps = some b ∧ b.component = BootRamCells.provider ctx.target.sail.memorySnapshot.memory := by
  let slot := targetMemorySlot ctx true
  have found : (assembly ctx).tables[position]? =
      some (BootRamCells.provider ctx.target.sail.memorySnapshot.memory) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  exact Option.map_eq_some_iff.mp found

variable {n : Nat}

/-- This wiring consults only the public boot claim, public capacities and
the original word and table openings. -/
def Installed (c : BootClaim) (caps : Vector Nat 130) (words : Opening n F) (cells : Array F) : Prop :=
  ∃ b, block? (context c [] (c.boot [])) caps = some b ∧
    let x := eval (Environment.fromArray cells (.empty F)) b.input
    BootRamCells.Installed c.image.memorySnapshot words b.capacity x.1.toList (x.2.toList.map Vector.toArray)

/-- The checked words used by RAM can be shared with the other providers. -/
theorem Installed.accepts {c : BootClaim} {caps : Vector Nat 130} {words : Opening n F} {cells : Array F}
    (ok : Installed c caps words cells) : BootChangeCheck.Accepts c.image.memorySnapshot words := by
  obtain ⟨_, _, rows⟩ := ok
  exact BootRamCells.Installed.accepts rows

/-- The public relation is exactly the fixed check at this position, including
the terminal padding and all rows of zero demand. -/
theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (words : Opening n F) (cells : SlotInput ctx caps F)
    (good : BootChangeCheck.Accepts c.image.memorySnapshot words)
    (decoded : ctx.target.sail.memorySnapshot = c.image.memorySnapshot.applyPatch (BootChangeCheck.entries words)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps words cells.toArray) := by
  obtain ⟨a, publicBlock, _⟩ := registered (context c [] (c.boot [])) caps
  obtain ⟨b, found, component⟩ := registered ctx caps
  have geom := congrArg (fun xs => xs[position]?)
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events)
  unfold block? at publicBlock found
  simp only [List.getElem?_map, publicBlock, found, Option.map_some, Option.some.injEq] at geom
  refine ⟨b, found, ?_⟩
  intro _ mask
  let env := Environment.fromArray cells.toArray (.empty F)
  have cap : a.capacity = b.capacity := congrArg (fun t => t.2.1) geom
  obtain ⟨bits, rows⟩ := Slots.same_input a b env geom
  dsimp only [env] at bits rows
  simp only [Installed, block?, publicBlock, Option.some.injEq, exists_eq_left', bits, rows, cap, component]
  rw [b.rows_eq_opened env mask]
  exact BootRamCells.installed_iff _ _ _ good decoded _ mask

end SP1Clean.Export.BootTables.Ram
