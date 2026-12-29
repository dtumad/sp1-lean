module

public import CleanArkLib.LogUp.Lookup
import Mathlib.Algebra.Field.ZMod
meta import CleanArkLib.LogUp.Lookup

/-! # Executable signed-lookup regressions -/

namespace CleanArkLibTest.LogUp
open CleanArkLib.LogUp Clean.Air.Flat.LogUpCircuit

example {F : Type} [FiniteField F] (k : Vector F 2) (mult : F) :
    logDerivative (Lookup.input k mult) = 0 ↔ mult = 2 :=
  (logDerivative_eq_zero_iff _).trans (Lookup.balanced_iff_two k mult)

/-- Replaying a fixed challenge tape cannot certify ledger balance.
One publisher serving two reads passes at the zero tuple challenge. -/
public theorem badCount_at_pole {F : Type} [FiniteField F] (k : Vector F 2)
    (a : Fin 3 → F) (r : Fin 2 → F) :
    ¬ Balanced (Lookup.input k 1) ∧ Lookup.run k 1 ![0, 0, 0] a r = true := by
  rw [Lookup.balanced_iff_two, Lookup.run_iff]
  constructor
  · rw [← one_add_one_eq_two]
    exact fun h => zero_ne_one (add_left_cancel ((add_zero (1 : F)).trans h))
  · right
    simp [Fingerprint.linear, Fin.sum_univ_two]

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def key : Vector (ZMod 101) 2 := #v[3, 7]
private def batch : Fin 3 → ZMod 101 := ![13, 17, 19]
private def coins : Fin 2 → ZMod 101 := ![23, 29]

-- The same two verifier reads pass both a regular draw and a simultaneous pole.
#guard Lookup.run key 2 ![2, 1, 5] batch coins
#guard Lookup.run key 2 ![0, 0, 0] batch coins

-- Every read still has a publisher. One push is missing from the count.
#guard !(Lookup.run key 1 ![1, 0, 0] batch coins)

-- The same wrong count can pass on a pole, as characterized by Lookup.run_iff.
#guard Lookup.run key 1 ![0, 0, 0] batch coins

-- With the original messages, only the final evaluation can detect the
-- changed helper. Recomputing the messages must also fail at this draw.
private def original := Lookup.claim key 2 ![2, 1, 5] batch
private def forged := { original with auxiliary := Vector.replicate 4 0 }
#guard !(forged.verify 0 (original.prove coins) coins)
#guard !(forged.verify 0 (forged.prove coins) coins)

-- A single entry has no Sumcheck rounds, but still requires a final check.
private def single : Claim (ZMod 101) 0 := ⟨⟨#v[1], #v[1]⟩, #v[1], ![1]⟩
#guard single.verify 1 Fin.elim0 Fin.elim0
#guard !(single.verify 0 Fin.elim0 Fin.elim0)

end CleanArkLibTest.LogUp
