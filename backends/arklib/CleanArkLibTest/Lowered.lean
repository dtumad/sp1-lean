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

open Backends.Circom CleanArkLib

private abbrev F := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Run the pinned Clean arithmetic lowering for the assertion y = 2x. The private
input follows the public input in Clean's signal numbering. -/
private def doubled := processOps (F := F) (VarMap.init 2 1 7)
  [.assert (.add (.mul (.const 2) (.var ⟨0⟩)) (.mul (.const (-1)) (.var ⟨1⟩)))]
  {nextSignal := 3}

private def accepts (publicValue privateValue : F) : Bool :=
  match doubled with
  | .ok (rows, next) => next == 3 &&
      check (x := 1) (w := 1) rows (fun _ => publicValue) (fun _ => privateValue)
  | .error _ => false

#guard accepts 2 4
#guard !accepts 2 5
#guard !accepts 3 4

-- The signed-product optimizer visits the scaled operand first in the second assertion.
-- At (2,3,4,1,3), b*c = 5, a*(b*c) = 3, and d*e = 3 in the field of seven elements.
private def nestedProducts : List (FlatOperation F) :=
  let v (i : Nat) : Expression F := .var ⟨i⟩
  let left := (v 0).mul ((v 1).mul (v 2))
  let right := (Expression.const (-1)).mul ((v 3).mul (v 4))
  [.assert (left.add right), .assert (right.add left)]

#guard ProductWitness.assertionAssignment? 7 1 nestedProducts #[2, 3, 4, 1, 3] ==
  some #[1, 2, 3, 4, 1, 3, 5, 3, 3, 3, 5, 3]

-- Repeated coefficients at one signal contribute independently. Signal zero is one.
private def duplicates : List (Constraint F) := [([(1, 1), (1, 2)], [(0, 1)], [(2, 1)])]
#guard check (x := 1) (w := 1) duplicates (fun _ => 2) (fun _ => 6)
#guard !(check (x := 1) (w := 1) duplicates (fun _ => 2) (fun _ => 4))

-- Each of the three sparse forms must refer only to declared columns.
#guard (ofConstraints? 0 0 ([([(1, 0)], [], [])] : List (Constraint F))).isNone
#guard (ofConstraints? 0 0 ([([], [(1, 0)], [])] : List (Constraint F))).isNone
#guard (ofConstraints? 0 0 ([([], [], [(1, 0)])] : List (Constraint F))).isNone

/-- A real Clean compilation at the small test field, with its public/private split. -/
public def doubledRows? : Option (List (CleanArkLib.SparseRow (ZMod 7))) := doubled.toOption.map Prod.fst

private abbrev K := ZMod 101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

-- Both assertions read the same private cell.
private def contradictoryOps : Operations K :=
  [.assert (.var ⟨0⟩), .assert (.add (.var ⟨0⟩) (.const 1))]

private def compiledConflict :=
  processOps (VarMap.init 1 1 101) contradictoryOps.toFlat {nextSignal := 2}

/-- A verifier with no public wires compiles the contradictory arithmetic assertions
and checks the sparse column bounds before constructing its Spartan input. -/
public def conflictingRows? : Option (List (SparseRow (ZMod 101))) :=
  match compiledConflict with
  | .error _ => none
  | .ok (reversed, _) =>
    let rows := reversed.reverse
    if inRange (size rows.length 0 1).n rows then some rows else none

#guard conflictingRows?.any fun rows => rows.length == 2

/-- The source contradiction rules out every private completion of the emitted rows. -/
public theorem conflicting_reject (rows : List (SparseRow (ZMod 101))) (built : conflictingRows? = some rows) :
    inRange (size rows.length 0 1).n rows = true ∧
    ∀ witness : Fin 1 → ZMod 101, check rows (fun _ : Fin 0 => 0) witness = false := by
  cases found : compiledConflict with
  | error e => simp [conflictingRows?, found] at built
  | ok pair =>
    obtain ⟨reversed, next⟩ := pair
    simp only [conflictingRows?, found] at built
    split at built
    next bound =>
      cases built
      refine ⟨bound, ?_⟩
      intro witness
      apply Bool.eq_false_iff.mpr
      intro checked
      have made : processOps (VarMap.init 1 1 101) contradictoryOps.toFlat {nextSignal := 2} =
          .ok (reversed.reverse.reverse, next) := by simpa [compiledConflict] using found
      have holds := constraints_of_check _ contradictoryOps _ _ _ made (fun _ : Fin 0 => 0) witness (by
        rw [Subsingleton.elim (fun a b : K => FiniteField.instDecidableEq a b) (ZMod.decidableEq 101)]
        exact checked)
      have flat := Circuit.constraintsHold_toFlat_iff.mpr holds
      let env := sourceEnvironment (VarMap.init 1 1 101) reversed.reverse.length (fun _ : Fin 0 => (0 : K)) witness
      change (env.get 0 = 0 ∧ (env.get 0 + 1 = 0 ∧ True)) at flat
      obtain ⟨zero, impossible, _⟩ := flat
      rw [zero, zero_add] at impossible
      exact one_ne_zero impossible
    next => contradiction

end CleanArkLibTest
