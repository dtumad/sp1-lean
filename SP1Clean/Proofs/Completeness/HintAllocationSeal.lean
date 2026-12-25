module

public import SP1Clean.Proofs.Operations.HintAllocationSeal
public import SP1Clean.Proofs.Completeness.HintSnapshotTables

/-! # Generate the bounded outgoing allocation seal

Clean's original singleton hint still supplies the complete outgoing queue state. The
local comparator generates only its own witness suffix. Its exact four signed messages
therefore agree with the original generated singleton at arbitrary canonical data.
-/

public section

open Clean hiding Table

namespace SP1Clean.HostHintSnapshot.Seal.Allocations
open Air.Flat Circuit HostHintQueue Semantics
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Build the comparison witnesses around the given authentic outgoing private state. -/
@[expose] def tableFor (hints : List Bytes) (limit : ℕ) (state : State (ZMod p)) (data : ProverData (ZMod p)) : Table (ZMod p) :=
  let c := component (p := p) hints limit
  let inputs : List (c.Input (ZMod p)) := [(1,state,1)]
  let own := c.inputData inputs data
  Table.build c inputs own (.empty _) (by change 1 ≤ UInt64.size; decide) (by
    apply (c.fixedRowsMatch_buildRows _ _ _ (mode := Seal.generation) rfl).mpr
    refine ⟨rfl,?_⟩
    intro i hi
    have : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact Seal.fixed_ticket state) (c.inputData_consistent inputs data)

/-- The generated row is checked on exactly the canonical state and public ceiling. -/
theorem tableFor_valid (hints : List Bytes) (limit : ℕ) (state : State (ZMod p)) (data : ProverData (ZMod p))
    (allowed : CumulativeBudget.Spec limit state.allocated) : (tableFor hints limit state data).Constraints := by
  unfold tableFor
  apply Table.build_constraints _ _ _ _ _ _ _
  intro row mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨⟨rfl,rfl⟩,allowed⟩

/-- The only physical difference from the original compiler is the comparator's appended cells. -/
theorem tableFor_prefix (hints : List Bytes) (limit : ℕ) (state : State (ZMod p)) (data : ProverData (ZMod p)) :
    (tableFor hints limit state data).table.map (·.extract 0 (size Inputs)) = (Seal.tableFor hints state data).table := by
  let c := component (p := p) hints limit
  let r : Inputs (ZMod p) := (1,state,1)
  let own := c.inputData [r] data
  let a := c.buildRow r own (.empty _)
  apply congrArg (fun x => [x])
  refine Eq.trans (b := (toElements r).toArray) ?_ ((Seal.component hints).buildRow_of_localLength_zero r _ _ rfl).symm
  have inside : size Inputs ≤ a.size := by
    rw [show a.size = c.width from c.size_buildRow ..,width]
    change 10 ≤ 10+20
    decide
  have committed :=  congrArg Vector.toArray (c.rowPrefix_buildRow r own (.empty _))
  suffices same : a.extract 0 (size Inputs) = (rowPrefix (size Inputs) a).toArray by exact same.trans committed
  apply Array.ext
  · simp [Array.size_extract,Nat.min_eq_left inside]
  · intro i h j
    have bound : i < size Inputs := by simpa using j
    have hi := bound.trans_le inside
    simp only [rowPrefix,List.getElem_toArray,List.getElem_ofFn,Array.getElem_extract,Nat.zero_add,Array.getElem?_eq_getElem hi,Option.getD_some]

/-- Every original signed interaction of the constructed table, including repeat messages
and disabled counts, uses the same input cells as before. -/
theorem tableFor_ledger (hints : List Bytes) (limit : ℕ) (state : State (ZMod p)) (data : ProverData (ZMod p))
    (ch : RawChannel (ZMod p)) : (tableFor hints limit state data).interactionsWith ch = (Seal.tableFor hints state data).interactionsWith ch := by
  let old := Seal.tableFor hints state data
  let wide := tableFor hints limit state data
  change wide.table.flatMap _ = old.table.flatMap _
  rw [← show wide.table.map (·.extract 0 (size Inputs)) = old.table from tableFor_prefix ..,List.flatMap_map]
  symm
  apply List.flatMap_congr
  intro row mem
  exact (strengthening hints limit).interactions ch trivial row wide.data old.data (wide.uniform_width row mem)

end SP1Clean.HostHintSnapshot.Seal.Allocations
