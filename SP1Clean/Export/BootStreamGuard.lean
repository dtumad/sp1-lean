module

public import SP1Clean.Export.BootEditWitness
public import SP1Clean.Export.BootStreamRows
public import SP1Clean.Native.Operations.WriteStreamBoundary

/-! # The WRITE boundary check on a decoded boot submission

The reply mask splits one public list into the requests already made and the
remaining replies. Boot starts with empty output streams. Only representability
of the resulting records needs a bound, supplied by the public stream budget.
-/

public section

namespace SP1Clean.Export.BootStreamGuard
open FormalModel BootExecution WriteEffects

variable {c : BootClaim} {layout : Layout}

/-- Both sides of the hook journal use the same cursor, even before checking
that the mask is a prefix. -/
theorem binds (w : EditWitness c layout) :
    (BootStreamRows.streams c w.endpoint).Binds (c.boot w.hints).host w.packed.target.host :=
  ⟨rfl, rfl, rfl, (List.take_append_drop w.endpoint.consumed.val c.publicInputs.replies).symm, rfl⟩

/-- The exact residual check for a layout of any size. -/
theorem inventory_iff (w : EditWitness c layout) :
    boundaryOK (c.boot w.hints).host w.packed.target.host = true ↔
      inventoryOK (BootStreamRows.streams c w.endpoint) = true := by
  rw [boundaryOK_iff, boundarySpec, (binds w).unique]
  exact and_iff_right (binds w)

/-- The same public bound used by the metadata and block providers discharges
the WRITE boundary guard for every checked assignment. -/
theorem boundaryOK_eq (w : EditWitness c layout) (good : w.Controls)
    (small : BootStreamRows.publicCost c layout.advice < 2^48) :
    boundaryOK (c.boot w.hints).host w.packed.target.host = true :=
  (inventory_iff w).mpr (BootStreamRows.inventory c w.advice good.2 small)

end SP1Clean.Export.BootStreamGuard
