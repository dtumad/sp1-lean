module

import CleanArkLibTest.CommittedCheck
import CleanArkLibTest.Counter
import CleanArkLibTest.Memory
import CleanArkLibTest.LogUp
import CleanArkLibTest.Lowered
import CleanArkLib.AssertionSpartan
import CleanArkLib.Table
import Clean.Gadgets.Equality
import Mathlib.Algebra.Field.ZMod
meta import CleanArkLibTest.Lowered
meta import CleanArkLib.Sparse
meta import CleanArkLib.Assertion
meta import Clean.Gadgets.Equality

/-! # Spartan consumes an actual Clean compilation through its public field coordinates. -/

namespace CleanArkLibTest
open CleanArkLib

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The same compiled assertion supports both public cuts. With one public field the
-- second field is supplied privately. With both public, an unequal pair must fail.
private def equalityCases : Bool :=
  letI : ProvableType (ProvablePair field field) := ProvablePair.instance
  (AssertionR1CS.compile (Gadgets.Equality.circuit (F := ZMod 7) field) 7 1).toOption.any fun system =>
    system.rows.length == 1 && system.signals == 3 &&
    check system.rows (fun _ : Fin 1 => 3) (fun _ : Fin 1 => 3) &&
    !check system.rows (fun _ : Fin 1 => 3) (fun _ : Fin 1 => 4) &&
    check system.rows (fun _ : Fin 2 => 3) (fun i : Fin 0 => i.elim0) &&
    !check system.rows (fun i : Fin 2 => if i.val = 0 then 3 else 4) (fun i : Fin 0 => i.elim0)

#guard equalityCases

-- The public prefix is empty. Rows and the extra input predicate must both hold on
-- one opening. Two distinct private assignments can satisfy them independently.
private def privateResidualCases : Bool :=
  letI : ProvableType (ProvablePair field field) := ProvablePair.instance
  (AssertionR1CS.compile (Gadgets.Equality.circuit (F := ZMod 7) field) 7 1).toOption.any fun system =>
    let pub := fun _ : Fin 0 => (0 : ZMod 7)
    let accepts (w : Fin 2 → ZMod 7) := system.checkWith pub w trivial (fun value _ => value.1 == 0)
    let equalWords := fun _ : Fin 2 => (1 : ZMod 7)
    let different := fun i : Fin 2 => (i.val : ZMod 7)
    let zeros := fun _ : Fin 2 => (0 : ZMod 7)
    check system.rows pub equalWords && !accepts equalWords &&
      (system.readInput pub different).1 == 0 && !accepts different && accepts zeros

#guard privateResidualCases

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

/-- The genuine BEQ fixture has 270 equations, 10 nonconstant public signals, and
292 remaining signal assignments. Spartan pads the row and column dimensions separately. -/
example :
    let pp := Spartan.PublicParams.forSize (size 270 10 292)
    pp.ℓ_m = 9 ∧ pp.ℓ_n = 10 ∧ 4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 = 57 := by decide

section
open OracleComp OracleSpec ProtocolSpec

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
private instance : SampleableType (ZMod 101) := inferInstanceAs (SampleableType (Fin 101))

variable (rows : List (SparseRow (ZMod 101)))
local notation "sz" => size rows.length 0 1
local notation "params" => Spartan.PublicParams.forSize sz
local instance : ∀ i, OracleInterface (R1CS.OracleStatement (ZMod 101) sz i) :=
  Spartan.WitnessAttachment.sourceOracleInterface sz

/-- Even a dishonest prover with arbitrary auxiliary input faces Spartan's bound
for the two incompatible conditions on a single private wire. -/
example (built : conflictingRows? = some rows) {ι σ : Type} (oSpec : OracleSpec.{0,0} ι)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp)) {Aux : Type} (aux : Aux)
    (prover : Prover oSpec _ Aux _ Unit (Spartan.pSpec (R := ZMod 101) sz)) :
    runProbability oSpec init impl
      (Reduction.mk prover (Spartan.oracleReduction (R := ZMod 101) sz oSpec).verifier.toVerifier)
      (spartanStatement rows (fun _ : Fin 0 => 0) 1) aux
      (fun _ out verified => (verified, out) ∈ Spartan.Terminal.relOut params) ≤
      Spartan.totalError (params).ℓ_m (params).ℓ_n (Fintype.card (ZMod 101)) := by
  obtain ⟨bound, impossible⟩ := conflicting_reject rows built
  exact spartan_falseStatement rows _ oSpec init impl bound impossible aux prover

end
end CleanArkLibTest
