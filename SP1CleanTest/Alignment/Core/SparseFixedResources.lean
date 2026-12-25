module

meta import SP1Clean.Export.SparseFixedBlock
meta import SP1CleanTest.Core.SparseTape
import SP1Clean.Export.SparseFixedBlock
public import SP1CleanTest.Core.SparseTape

/-! # Physical fixed resources for a mixed HINT_READ, load, store and control tape -/

public section

open Clean hiding Table

namespace SP1CleanTest.Alignment.Core.SparseFixedResources
open Circuit Air.Flat SP1Clean SP1Clean.TraceGen SP1CleanTest.Core.SparseTape

private def weight (t : Table (ZMod SP1Prime)) : Nat :=
  (t.interactions.map Interaction.mult).sum.val

def counts? (events : List Machine.ExecutionEvent) : Option (Nat × Nat × Nat × Nat) :=
  match SparseTape.retirements? image source events with
  | none => none
  | some (groups,out) => (SparseTape.fixedTables? image source out.1.state events groups out.1 (.empty _) (.empty _)).map fun ts =>
      (weight (ts .program),weight (ts (.permission true)),weight (ts (.hint false)),weight (ts (.hint true)))

/-- Eight fetches, eight STORE bytes and sixteen padded HINT_READ bytes, together with one
incoming node read and three word reads (the aligned terminal word is requested twice). -/
theorem mixed_sparse_tape : counts? tape = some (8,24,1,3) := by native_decide

/-- With no retirements, the closing snapshot still reads the original aligned hint and its padded word. -/
theorem empty_tape : counts? [] = some (0,0,1,2) := by native_decide

end SP1CleanTest.Alignment.Core.SparseFixedResources
