module

public import CleanArkLib.Sparse
public import Mathlib.Data.ZMod.Basic
import CleanArkLib.Flatten
import Clean.Backends.Circom.R1CS
meta import CleanArkLib
meta import ToClean.Backends.Circom.ProductWitness
meta import Clean.Backends.Circom.R1CS
meta import Clean.Utils.Field

/-! # Conformance of the sparse R1CS adapter -/

namespace CleanArkLibTest

open Clean Backends.Circom CleanArkLib

private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Run the pinned Clean arithmetic lowering for the assertion y = 2x. The private
input follows the public input in Clean's signal numbering. -/
private def doubled : Except String (CompiledConstraints F) := do
  let plan ← prepareCircuitPlanFromFlat "doubled" 7 2 [] []
    [.assert (.add (.mul (.const 2) (.var ⟨0⟩)) (.mul (.const (-1)) (.var ⟨1⟩)))] 1 1
  compileConstraintsFromPlan plan

private def accepts (publicValue privateValue : F) : Bool :=
  match doubled with
  | .ok cc => cc.nVars == 3 &&
      check (x := 1) (w := 1) cc.constraints (fun _ => publicValue) (fun _ => privateValue)
  | .error _ => false

#guard accepts 2 4
#guard !accepts 2 5
#guard !accepts 3 4

-- The compiler can absorb one product per equation. Reversing the operands
-- changes which intermediate signals must be emitted.
private def nestedProducts : List (FlatOperation F) :=
  let v (i : Nat) : Expression F := .var ⟨i⟩
  let left := (v 0).mul ((v 1).mul (v 2))
  let right := (Expression.const (-1)).mul ((v 3).mul (v 4))
  [.assert (left.add right), .assert (right.add left)]

#guard ProductWitness.assertionAssignment? 7 1 nestedProducts #[2, 3, 4, 1, 3] ==
  some #[1, 2, 3, 4, 1, 3, 5, 3, 5, 4]

-- At (2,3,4,1), b*c+d = 6 and a*(b*c+d) = 5 in the field of seven
-- elements. The same computed wire must not make e = 4 pass the assertion.
private def shiftedProduct : List (FlatOperation F) :=
  let v (i : Nat) : Expression F := .var ⟨i⟩
  [.assert (((v 0).mul (((v 1).mul (v 2)).add (v 3))).add ((Expression.const (-1)).mul (v 4)))]

private def shiftedCheck (e : F) : Option Bool :=
  let inputs := #[2, 3, 4, 1, e]
  let witness := ProductWitness.assertionAssignment? 7 1 shiftedProduct inputs (numPrvInputs := 1)
  let compiled := do
    let plan ← prepareCircuitPlanFromFlat "shiftedProduct" 7 5 [] [] shiftedProduct 1 1
    compileConstraintsFromPlan plan
  match compiled, witness with
  | .ok cc, some signals =>
    if cc.nVars == 7 && signals == #[1, 2, 3, 4, 1, e, 6] then
      some (check (x := 4) (w := 2) cc.constraints (fun i => signals[i.val + 1]!)
        (fun i => signals[i.val + 5]!))
    else none
  | _, _ => none

#guard shiftedCheck 5 == some true
#guard shiftedCheck 4 == some false

-- The last operand is a local witness after all four private inputs. Its repeated
-- linear check is deduplicated at O0. The nested product still allocates one wire.
private def privateLocal (submitted : F) : Option Bool := do
  let stored : FlatOperation F := .witness 1 (.ir [] (.lit #v[.const 5]))
  let eqFive : FlatOperation F := .assert (.add (.var ⟨4⟩) (.const (-5)))
  let ops := [stored, eqFive, eqFive] ++ shiftedProduct
  let inputs : Array F := #[2, 3, 4, 1]
  let plan ← (prepareCircuitPlanFromFlat "privateLocal" 7 4 [] [] ops 1 4).toOption
  let cc ← (compileConstraintsFromPlan plan).toOption
  let z ← ProductWitness.assertionAssignment? 7 1 ops inputs (numPrvInputs := 4)
  let publicCut ← ProductWitness.assertionAssignment? 7 1 ops inputs
  if cc.nPubInputs == 0 && cc.nPrvInputs == 4 && cc.nVars == 7 && cc.constraints.length == 3 &&
      z == #[1, 2, 3, 4, 1, 5, 6] && z == publicCut then
    some (check (x := 0) (w := 6) cc.constraints (fun i => i.elim0)
      (fun i => if i.val == 4 then submitted else z[i.val + 1]!))
  else none

#guard privateLocal 5 == some true
#guard privateLocal 4 == some false

-- A missing fifth input cannot alias the intermediate wire allocated at signal 5.
#guard (ProductWitness.assertionAssignment? 7 1 shiftedProduct #[2, 3, 4, 1]).isNone
#guard (ProductWitness.assertionAssignment? 7 1 shiftedProduct #[2, 3, 4, 1, 5]
  (numPrvInputs := 6)).isNone

-- Repeated coefficients at one signal contribute independently. Signal zero is one.
private def duplicates : List (Constraint F) := [([(1, 1), (1, 2)], [(0, 1)], [(2, 1)])]
#guard check (x := 1) (w := 1) duplicates (fun _ => 2) (fun _ => 6)
#guard !(check (x := 1) (w := 1) duplicates (fun _ => 2) (fun _ => 4))

-- Each of the three sparse forms must refer only to declared columns.
#guard (ofConstraints? 0 0 ([([(1, 0)], [], [])] : List (Constraint F))).isNone
#guard (ofConstraints? 0 0 ([([], [(1, 0)], [])] : List (Constraint F))).isNone
#guard (ofConstraints? 0 0 ([([], [], [(1, 0)])] : List (Constraint F))).isNone

/-- A real Clean compilation at the small test field, with its public/private split. -/
public def doubledRows? : Option (List (CleanArkLib.SparseRow (ZMod 7))) := doubled.toOption.map (·.constraints)

private abbrev K := ZMod 101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

-- Both assertions read the same private cell.
private def contradictoryOps : Operations K :=
  [.assert (.var ⟨0⟩), .assert (.add (.var ⟨0⟩) (.const 1))]

private def conflictPlan :=
  prepareCircuitPlanFromFlat "conflict" 101 1 [] [] contradictoryOps.toFlat 1 1

/-- A verifier with no public wires compiles the contradictory arithmetic assertions
and checks the sparse column bounds before constructing its Spartan input. -/
public def conflictingRows? : Option (List (SparseRow (ZMod 101))) :=
  match conflictPlan with
  | .error _ => none
  | .ok plan =>
    match compileConstraintsFromPlan plan with
    | .error _ => none
    | .ok cc =>
      let rows := cc.constraints
      if inRange (size rows.length 0 1).n rows then some rows else none

#guard conflictingRows?.any fun rows => rows.length == 2

/-- The source contradiction rules out every private completion of the emitted rows. -/
public theorem conflicting_reject (rows : List (SparseRow (ZMod 101))) (built : conflictingRows? = some rows) :
    inRange (size rows.length 0 1).n rows = true ∧
    ∀ witness : Fin 1 → ZMod 101, check rows (fun _ : Fin 0 => 0) witness = false := by
  cases prepared : conflictPlan with
  | error e => simp [conflictingRows?, prepared] at built
  | ok plan =>
    simp only [conflictingRows?, prepared] at built
    cases compiled : compileConstraintsFromPlan plan with
    | error e => simp [compiled] at built
    | ok cc =>
      simp only [compiled] at built
      split at built
      next bound =>
        cases built
        refine ⟨bound, ?_⟩
        intro witness
        apply Bool.eq_false_iff.mpr
        intro checked
        unfold conflictPlan at prepared
        have same := (prepareCircuitPlanFromFlat_valid prepared).2.1
        have holds := constraints_of_check contradictoryOps same compiled (fun _ : Fin 0 => 0) witness (by
          rw [Subsingleton.elim (fun a b : K => FiniteField.instDecidableEq a b) (ZMod.decidableEq 101)]
          exact checked)
        have flat := Circuit.constraintsHold_toFlat_iff.mpr holds.1
        let env := sourceEnvironment plan.vm cc.constraints.length (fun _ : Fin 0 => (0 : K)) witness
        change (env.get 0 = 0 ∧ (env.get 0 + 1 = 0 ∧ True)) at flat
        obtain ⟨zero, impossible, _⟩ := flat
        rw [zero, zero_add] at impossible
        exact one_ne_zero impossible
      next => contradiction

end CleanArkLibTest
