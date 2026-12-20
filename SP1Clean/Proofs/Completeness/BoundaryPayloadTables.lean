module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadPadding
public import ToClean.Air.DemandPadding
import ToClean.Air.GuardedDemandTable

/-! # Constructing the four dynamic payload tables at their exact demand heights

Each physical table is built by the native component's own witness generator. Its
local constraints hold on every generated and padding row through the formal
circuit completeness theorem.
-/

public section

open Clean hiding Table

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

private def demandTable (c : Component SP1Field) (free : ∀ rs, c.FixedRowsMatch rs) (rows : List (c.Input SP1Field))
    (padding : c.Input SP1Field) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) : Table SP1Field :=
  Table.ofInputs c (demandRows rows padding) data ((demandRows_length ..).trans_le fit) free

private theorem demandTable_checked (c : Component SP1Field) (free : ∀ rs, c.FixedRowsMatch rs) (rows : List (c.Input SP1Field))
    (padding : c.Input SP1Field) (data : ProverData SP1Field) (fit) (P : c.Input SP1Field → Prop) (ok : ∀ x ∈ rows, P x) (pad : P padding)
    (honest : ∀ own x, P x → c.circuit.ProverAssumptions x own (.empty _)) :
    (demandTable c free rows padding data fit).Constraints := by
  apply (Table.ofInputs_valid c (demandRows rows padding) data ((demandRows_length ..).trans_le fit) free _).1
  exact fun x m => honest _ _ (demandRows_all rows padding P ok pad x m)

/-- Physical RAM table receiving every active original transfer. -/
def ramTable (rows : List (Ram SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :=
  demandTable ramComponent (fun _ => trivial) rows Ram.padding data fit

/-- Physical host table receiving every active original HINT_READ or WRITE header. -/
def hostTable (rows : List (Host SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :=
  demandTable hostComponent (fun _ => trivial) rows Host.padding data fit

/-- Physical prefix table preserving every signed receipt occurrence. -/
def partTable (rows : List (Part SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :=
  demandTable partComponent (fun _ => trivial) rows Part.padding data fit

/-- Physical retirement table with a single complete cutoff per contributing clock. -/
def retirementTable (limit : ℕ) (rows : List (Retirement SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :=
  demandTable (retirementComponent limit) (fun _ => trivial) rows Retirement.padding data fit

theorem ramTable_component (rows : List (Ram SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :
    (ramTable rows data fit).component = ramComponent := by rfl

theorem hostTable_component (rows : List (Host SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :
    (hostTable rows data fit).component = hostComponent := by rfl

theorem partTable_component (rows : List (Part SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :
    (partTable rows data fit).component = partComponent := by rfl

theorem retirementTable_component (limit : ℕ) (rows : List (Retirement SP1Field)) (data : ProverData SP1Field) (fit : demandHeight rows.length ≤ UInt64.size) :
    (retirementTable limit rows data fit).component = retirementComponent limit := by rfl

private theorem demand_inputs (c : Component SP1Field) (free : ∀ rs, c.FixedRowsMatch rs) (rows : List (c.Input SP1Field))
    (padding : c.Input SP1Field) (data evaluation : ProverData SP1Field) (fit) :
    (demandTable c free rows padding data fit).table.map (fun a => c.rowInput (.fromArray a evaluation)) = demandRows rows padding :=
  Table.build_inputs c _ _ _ ((demandRows_length ..).trans_le fit) (free _) (c.inputData_consistent _ data) evaluation

theorem ramTable_inputs (rows : List (Ram SP1Field)) (data evaluation : ProverData SP1Field) (fit) :
    (ramTable rows data fit).table.map (fun a => ramComponent.rowInput (.fromArray a evaluation)) = demandRows rows Ram.padding :=
  demand_inputs ramComponent _ rows Ram.padding data evaluation fit

theorem hostTable_inputs (rows : List (Host SP1Field)) (data evaluation : ProverData SP1Field) (fit) :
    (hostTable rows data fit).table.map (fun a => hostComponent.rowInput (.fromArray a evaluation)) = demandRows rows Host.padding :=
  demand_inputs hostComponent _ rows Host.padding data evaluation fit

theorem partTable_inputs (rows : List (Part SP1Field)) (data evaluation : ProverData SP1Field) (fit) :
    (partTable rows data fit).table.map (fun a => partComponent.rowInput (.fromArray a evaluation)) = demandRows rows Part.padding :=
  demand_inputs partComponent _ rows Part.padding data evaluation fit

theorem retirementTable_inputs (l : ℕ) (rows : List (Retirement SP1Field)) (data evaluation : ProverData SP1Field) (fit) :
    (retirementTable l rows data fit).table.map (fun a => (retirementComponent l).rowInput (.fromArray a evaluation)) = demandRows rows Retirement.padding :=
  demand_inputs (retirementComponent l) _ rows Retirement.padding data evaluation fit

attribute [local irreducible] demandTable

/-- Original bounded clocks and words pay every real and padding RAM row. -/
theorem ramTable_checked (rows : List (Ram SP1Field)) (data : ProverData SP1Field) (fit)
    (ok : ∀ r ∈ rows, IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64) :
    (ramTable rows data fit).Constraints := by
  exact demandTable_checked ramComponent (fun _ => trivial) rows Ram.padding data fit
    (fun r => IsBool r.active ∧ r.clock.Bounded ∧ r.prior.isU64 ∧ r.next.isU64) ok Ram.padding_valid (fun _ _ h => h)

/-- All generated and disabled host rows satisfy the same signed amount equations. -/
theorem hostTable_checked (rows : List (Host SP1Field)) (data : ProverData SP1Field) (fit) (ok : ∀ r ∈ rows, r.Valid) :
    (hostTable rows data fit).Constraints := by
  exact demandTable_checked hostComponent (fun _ => trivial) rows Host.padding data fit Host.Valid ok Host.padding_valid (fun _ _ h => h)

/-- The independently padded prefix table is valid on its generated inputs. -/
theorem partTable_checked (rows : List (Part SP1Field)) (data : ProverData SP1Field) (fit) (ok : ∀ r ∈ rows, r.Valid) :
    (partTable rows data fit).Constraints := by
  exact demandTable_checked partComponent (fun _ => trivial) rows Part.padding data fit Part.Valid ok Part.padding_valid (fun _ _ h => h)

/-- The independently padded retirement table constrains each true semantic cut. -/
theorem retirementTable_checked (limit : ℕ) (rows : List (Retirement SP1Field)) (data : ProverData SP1Field) (fit)
    (ok : ∀ r ∈ rows, r.Valid limit) : (retirementTable limit rows data fit).Constraints := by
  exact demandTable_checked (retirementComponent limit) (fun _ => trivial) rows Retirement.padding data fit (Retirement.Valid limit) ok (Retirement.padding_valid limit) (fun _ _ h => h)

end SP1Clean.BoundaryPayload
