module

public import BootTables.Public
public import SP1CleanTest.Alignment.Core.BootElf

/-! # One public table system for both ELF paths

The native runner checks each candidate and each mutation using
`EditWitness.check`. The theorem here applies to any such candidate,
including a fabricated vector. It uses only the public file and the
capacities from the executable regression.
-/

public section

namespace SP1CleanTest.Core.BootElf
open SP1Clean SP1Clean.Semantics SP1Clean.FormalModel SP1Clean.Export
open SP1Clean.Export.BootExecution SP1Clean.Export.BootTables

/-- The smaller policy is the same for either input to HINT_READ. -/
@[expose] def policy : Packed.Policy := fun _ => layout

theorem budget : claim.limits.LE InstalledAssembly.fixedProviderPreset := by
  rw [claim_limits]
  unfold ResourceLimits.LE
  decide

private theorem safe (c : BootClaim) (same : c.limits = claim.limits) : layout.Safe c := by
  unfold SP1Clean.Export.BootExecution.Layout.Safe
  rw [same, claim_limits]
  simp only [layout, BootExecution.slotBudget, Vector.getElem_ofFn, Vector.toList_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i
  split_ifs <;> decide

/-- Recover the relation actually checked on each branch, without assuming
a successful run, an honest assignment or correct control fields. -/
theorem assignment_iff (c : BootClaim) (loaded : claim.resolve? = some c)
    (w : EditWitness c layout) : w.check = true ↔ Public.Satisfies policy c w := by
  obtain ⟨image, _, rfl⟩ := Option.map_eq_some_iff.mp loaded
  exact Public.check_iff policy _ w budget (safe _ rfl)

/-- Both calls inspect the same installation before HINT_READ runs. -/
theorem installation (c : BootClaim) (loaded : claim.resolve? = some c) :
    Parameters.install? policy claim = some (Parameters.program c layout) := by
  rw [Parameters.install?, loaded]
  rfl

end SP1CleanTest.Core.BootElf
