module

public import CleanArkLib.Sparse
public import Mathlib.Data.ZMod.Basic
import CleanArkLib.Flatten
import Clean.Backends.Circom.R1CS
meta import CleanArkLib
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

end CleanArkLibTest
