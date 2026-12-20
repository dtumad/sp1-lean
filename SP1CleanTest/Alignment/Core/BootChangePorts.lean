module

meta import SP1Clean.Export.BootChangePorts
public import SP1Clean.Export.BootChangePorts

/-! # Changed-word pulls on one fixed verifier layout -/

public section

open Clean

namespace SP1CleanTest.Core.BootChangePorts
open Air.Flat Circuit SP1Clean SP1Clean.Semantics SP1Clean.FinalMemoryChange SP1Clean.Export.BootChangePorts

private def wires : Var (Opening 3) SP1Field := varFromOffset (Opening 3) 0

def inspect (words : Opening 3 SP1Field) : Nat × Nat × SP1Field × SP1Field :=
  let env := Environment.fromArray (toElements words).toArray (.empty SP1Field)
  let ledger := (ports wires).map (AbstractInteraction.eval env)
  let total (q : MemLoc) := balanceOf ledger (pullKey q).msg
  (ledger.length, count (eval env wires), total (.reg 0), total (.ram 0))

-- Low RAM and register zero share an address. Merging their tags, reversing
-- the sign, or charging a vacant site as native would change this result.
example : inspect #v[live (.reg 0, 7), live (.ram 0, 9), encodeSlot none] =
    (3, 2, -1, -1) := by native_decide

-- Every repeated physical key remains visible even when the opening would
-- later fail the distinctness check. Dropping a duplicate loses one pull.
example : inspect #v[live (.ram 0, 9), live (.ram 0, 9), encodeSlot none] =
    (3, 2, 0, -2) := by native_decide

-- No edits still reserve all three symbolic sites.
example : inspect (Vector.replicate 3 (encodeSlot none)) = (3, 0, 0, 0) := by native_decide

end SP1CleanTest.Core.BootChangePorts
