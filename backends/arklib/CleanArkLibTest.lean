module

import CleanArkLibTest.Lowered
import CleanArkLib.Spartan
import Mathlib.Algebra.Field.ZMod
meta import CleanArkLibTest.Lowered
meta import CleanArkLib.Sparse

/-! # Spartan consumes an actual Clean compilation through its public field coordinates. -/

namespace CleanArkLibTest
open CleanArkLib

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Cross the actual module boundary at runtime, with no default on a compiler error.
#guard doubledRows?.any fun rows => check (x := 1) (w := 1) rows (fun _ => 2) (fun _ => 4)
#guard !(doubledRows?.any fun rows => check (x := 1) (w := 1) rows (fun _ => 2) (fun _ => 5))

/-- The successful sparse check on the actual compiled output supplies the Spartan witness. -/
example :
    (∃ rows, doubledRows? = some rows ∧ check (x := 1) (w := 1) rows (fun _ => 2) (fun _ => 4) = true) ↔
    ∃ rows, doubledRows? = some rows ∧ inRange (size rows.length 1 1).n rows = true ∧
      (spartanStatement rows (fun _ : Fin 1 => 2) 1, (fun _ : Fin 1 => (4 : ZMod 7))) ∈
        Spartan.WitnessAttachment.relIn (size rows.length 1 1) := by
  apply exists_congr
  intro rows
  apply and_congr_right
  intro _
  constructor
  · intro good
    have bound := ((relation_iff _ _ _).mp ((check_iff _ _ _).mp good)).1
    exact ⟨bound, (spartanStatement_iff _ _ bound _).mpr good⟩
  · rintro ⟨bound, valid⟩
    exact (spartanStatement_iff _ _ bound _).mp valid

/-- The genuine BEQ fixture has 510 equations, 10 nonconstant public signals, and
501 remaining signal assignments. Spartan pads the row and column dimensions separately. -/
example :
    let pp := Spartan.PublicParams.forSize (size 510 10 501)
    pp.ℓ_m = 9 ∧ pp.ℓ_n = 10 ∧ 4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 = 57 := by decide

end CleanArkLibTest
