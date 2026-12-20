module

public import BootTables.Provider
public import SP1Clean.Export.BootRamCells
import SP1Clean.Export.BootHintSource

/-! # RAM provider columns at public offsets

The sparse edit relation uses the public slot capacity. Here it replaces
the entire fixed component check on the original assembly's final RAM block.
The surrounding ensemble still checks all interactions on the same cells.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Ram
open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload FinalMemoryChange SlotEnsemble
open CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

/-- The final RAM provider follows the fixed physical registry. -/
@[expose] def position := WriteMixedFixedResources.position (.final true)

variable {n : Nat}

/-- This wiring consults only the public boot claim, public capacities and
the original word and table openings. -/
@[expose] def Installed (c : BootClaim) (caps : Vector Nat 130) (words : Opening n SP1Field) (cells : Array SP1Field) : Prop :=
  publicProvider c caps position cells fun m flags rows =>
    BootRamCells.Installed c.image.memorySnapshot words m flags rows

/-- The checked words used by RAM can be shared with the other providers. -/
theorem Installed.accepts {c : BootClaim} {caps : Vector Nat 130} {words : Opening n SP1Field} {cells : Array SP1Field}
    (ok : Installed c caps words cells) : BootChangeCheck.Accepts c.image.memorySnapshot words := by
  obtain ⟨_, _, rows⟩ := ok
  exact BootRamCells.Installed.accepts rows

/-- The public relation is exactly the fixed check at this position, including
the terminal padding and all rows of zero demand. -/
theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (words : Opening n SP1Field) (cells : SlotInput ctx caps SP1Field)
    (good : BootChangeCheck.Accepts c.image.memorySnapshot words)
    (decoded : ctx.target.sail.memorySnapshot = c.image.memorySnapshot.applyPatch (BootChangeCheck.entries words)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps words cells.toArray) := by
  let slot := targetMemorySlot ctx true
  have found : (assembly ctx).tables[position]? =
      some (BootRamCells.provider ctx.target.sail.memorySnapshot.memory) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  unfold Installed
  refine provider_matches c caps ctx events cells position (by decide) _ found _ ?_
  intro width m input mask _
  exact BootRamCells.installed_iff _ _ _ good decoded _ mask

end SP1Clean.Export.BootTables.Ram
