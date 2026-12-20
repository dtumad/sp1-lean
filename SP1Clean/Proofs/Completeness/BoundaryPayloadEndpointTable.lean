module

public import SP1Clean.Native.Operations.BoundaryPayloadEndpoints
public import SP1Clean.Math.SP1Field
public import ToClean.Air.GuardedDemandTable

/-! # Compiling the single payload endpoint

The generator reserves one row, whose terminal rank is the final sparse rank.
Its source multiplicity is exactly one, even when the execution has no contributing
retirements. Both complete payload measurements belong to the public context.
-/

public section

open Clean hiding Table

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

private theorem private_fixed {I : TypeMap} [ProvableType I] (mode : PreallocatedMode SP1Field I)
    (cells : I (Cell SP1Field)) (program : mode.input .idx = pure cells)
    (private_ : ∀ c ∈ (toElements cells).toList, c.isFixed = false) (row : I SP1Field) : mode.FixedAt 0 row := by
  simp only [PreallocatedMode.FixedAt,program,Witgen.M.pure_def]
  rw [List.forall₂_iff_get]
  refine ⟨by simp,?_⟩
  intro j left right
  have off := private_ _ (List.getElem_mem left)
  cases eq : (toElements cells).toList[j] <;> simp [eq,Cell.isFixed,Cell.FixedMatches] at *

private theorem fixed_input (limit initial final rank : ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let c := endpointsComponent limit initial final (p := SP1Prime)
    c.FixedRowsMatch ([(Address.ofNat rank,1)].map (c.buildRow · data hint)) := by
  let c := endpointsComponent limit initial final (p := SP1Prime)
  apply (c.fixedRowsMatch_buildRows _ _ _ (mode := _) rfl).mpr
  refine ⟨rfl,?_⟩
  intro i inside
  change i < 1 at inside
  obtain rfl : i = 0 := by omega
  apply private_fixed _ (privateWithMultiplicity (Private := fields 3)
    (Vector.ofFn fun j => .hintGet (cutChannel (p := SP1Prime)).name 3 0 j)) rfl (privateWithMultiplicity_unfixed _)

/-- The singleton endpoint table for the original complete source and target sizes. -/
@[expose] def endpointTable (limit initial final rank : ℕ) (data : ProverData SP1Field) : Table SP1Field :=
  let c := endpointsComponent limit initial final (p := SP1Prime)
  let rows : List (c.Input SP1Field) := [(Address.ofNat rank,1)]
  let own := c.inputData rows data
  Table.build c rows own (.empty _) (by change 1 ≤ UInt64.size; decide) (by exact fixed_input limit initial final rank own _)
    (c.inputData_consistent rows data)

/-- The single physical row keeps both the actual terminal rank and its unit source gate under final prover data. -/
theorem endpointTable_inputs (limit initial final rank : ℕ) (data evaluation : ProverData SP1Field) :
    (endpointTable limit initial final rank data).table.map
      (fun a => (endpointsComponent limit initial final).rowInput (.fromArray a evaluation)) = [(Address.ofNat rank,1)] :=
  Table.build_inputs (endpointsComponent limit initial final) _ _ _ (by change 1 ≤ UInt64.size; decide)
    (fixed_input limit initial final rank _ _) ((endpointsComponent limit initial final).inputData_consistent _ data) evaluation

/-- The canonical terminal rank fits the row, and both public sizes pass their native test. -/
theorem endpointTable_checked (limit initial final rank : ℕ) (data : ProverData SP1Field) (bounds : EndpointsFit limit initial final) :
    (endpointTable limit initial final rank data).Constraints := by
  unfold endpointTable
  apply Table.build_constraints
  intro r member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨bounds,rfl,Address.bounded_ofNat _⟩

end SP1Clean.BoundaryPayload
