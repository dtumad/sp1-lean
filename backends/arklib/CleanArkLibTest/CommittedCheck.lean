module

import CleanArkLib.CommittedCheck

/-! # Two openings at a shared first message

A constant hash permits the responder to open the challenge bit itself.
Every fixed bit passes only half the time. The reduction must charge the
difference to a collision under the same key.
-/

namespace CleanArkLibTest.CommittedCheck
open CleanArkLib.CommittedCheck OracleComp
open scoped ENNReal

private def constantHash : CollisionResistance.KeyedHashFamily Unit (Bool × Unit) Unit :=
  ⟨pure (), fun _ _ => ()⟩

private def responder : Prover Unit Bool Unit Unit Unit Bool :=
  ⟨fun _ => pure ((), ()), fun _ _ _ bit => pure (bit, ())⟩

private def testBit (message challenge : Bool) : Prop := challenge = message

private theorem fixed (message : Bool) :
    Pr{let r ← $ᵗ Bool}[testBit message r] ≤ 2⁻¹ := by
  change Pr{let r ← $ᵗ Bool}[r = message] ≤ _
  rw [SampleableType.prEvent_uniformSample_eq_singleton]
  norm_num

private theorem adaptive :
    falseAcceptance constantHash.toCommitment responder ($ᵗ Bool) (fun _ => False) testBit = 1 := by
  unfold falseAcceptance
  simp [start, resume, responder, Wins, testBit, constantHash, CollisionResistance.KeyedHashFamily.toCommitment,
    bind_pure_comp]

example :
    (2 : ℝ≥0∞)⁻¹ ≤ CollisionResistance.keyedCRAdvantage constantHash
      (CollisionResistance.bindingAdversary_toKeyedCRAdversary
        (bindingProver constantHash.toCommitment responder ($ᵗ Bool))) := by
  have h := hash_falseAcceptance_sq_le responder ($ᵗ Bool) (fun _ => False) testBit constantHash (fun m _ => fixed m)
  dsimp only at h
  rw [adaptive, one_pow, one_mul] at h
  by_contra! small
  have strict := ENNReal.add_lt_add_of_lt_of_le (b := (2 : ℝ≥0∞)⁻¹) (d := (2 : ℝ≥0∞)⁻¹)
    (by norm_num) small le_rfl
  exact (not_lt_of_ge h) (strict.trans_eq ENNReal.inv_two_add_inv_two)

end CleanArkLibTest.CommittedCheck
