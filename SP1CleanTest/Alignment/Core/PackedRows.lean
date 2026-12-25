module

meta import ToClean.Air.EnsembleCheck
meta import ToClean.Air.PackedRows
public import Mathlib.Basic.Logic.Basic
public import ToClean.Air.PackedRows
public import ToClean.Air.EnsembleCheck

/-! # Ordered compaction and the characteristic bound -/

public section

open Clean

namespace SP1CleanTest.Core.PackedRows
open Circuit Air.Flat

def compareRows {p : Nat} [Fact p.Prime] (xs ys : List (ZMod p × ZMod p)) : Bool :=
  let wrap := fun x : ZMod p × ZMod p => (x.1, #v[x.2])
  checkLogUpBalance (Air.Flat.PackedRows.ledger (Row := fields 1) (F := ZMod p)
    { name := "test.compaction", Guarantees _ _ := True } (xs.map wrap) (ys.map wrap))

section
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

-- Inactive rows may move and their payload is not observed.
example : compareRows (p := 17) [(0, 4), (1, 9), (0, 3), (1, 2), (1, 9)]
    [(1, 9), (1, 2), (1, 9), (0, 15)] = true := by native_decide

-- Same multiset, different order. The middle zero payload is active.
example : compareRows (p := 17) [(1, 2), (0, 5), (1, 0), (1, 2)]
    [(1, 2), (1, 2), (1, 0)] = false := by native_decide

example : compareRows (p := 17) [(0, 1), (0, 0)] [] = true := by native_decide
end

section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- Outside the count bound, ranks zero and three coincide. Swapping the
-- first and last payloads really does preserve all signed balances.
example : compareRows (p := 3) [(1, 1), (1, 0), (1, 0), (1, 2)]
    [(1, 2), (1, 0), (1, 0), (1, 1)] = true := by native_decide
end

end SP1CleanTest.Core.PackedRows
