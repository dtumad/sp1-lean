module

public import CompPoly.Fields.Extension
public import CompPoly.Fields.KoalaBear.Basic
public import SP1Clean.Math.SepticCertificate
import Mathlib.Tactic.NormNum.Prime

/-! # The released SP1 degree-seven extension of KoalaBear

The modulus is `X^7 - 3X - 5`. CompPoly supplies the executable coefficient arithmetic,
the quotient-field laws and the soundness theorem for its Rabin certificates.
-/

@[expose] public section

namespace SP1Clean.Septic
open CompPoly.Extension CompPoly.RabinCert Polynomial

/-- Presentation in ascending coefficient order, as in SP1's septic extension. -/
def params : ExtensionParams KoalaBear.Field where
  d := 7
  two_le := by decide
  lower := #v[-5,-3,0,0,0,0,0]
  q := KoalaBear.fieldSize

open Certificate (modulus)

private theorem denotes : toPoly KoalaBear.fieldSize modulus = params.poly := by
  have c5 : ((2130706428 : ℕ) : KoalaBear.Field) = -5 := by decide
  have c3 : ((2130706430 : ℕ) : KoalaBear.Field) = -3 := by decide
  simp only [modulus,toPoly_cons,toPoly_nil,c5,c3,Nat.cast_zero,Nat.cast_one,map_neg,map_zero,map_one]
  rw [ExtensionParams.poly]
  change _ = X ^ 7 + ∑ i : Fin 7, C (params.lowerCoeff i) * X ^ (i : ℕ)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num [params,ExtensionParams.lowerCoeff]
  rw [show params.lower[0] = -5 from rfl, show params.lower[1] = -3 from rfl,
    show params.lower[2] = 0 from rfl, show params.lower[3] = 0 from rfl,
    show params.lower[4] = 0 from rfl, show params.lower[5] = 0 from rfl,
    show params.lower[6] = 0 from rfl]
  simp only [map_neg,map_zero]
  ring


private theorem frob_ok :
    runChain KoalaBear.fieldSize modulus [0,1] Certificate.frobSteps = some Certificate.rp := by rfl

private theorem frob_exp : chainExp 1 Certificate.frobSteps = KoalaBear.fieldSize := by rfl

/-- The modulus used in released global interactions is irreducible over the actual base field. -/
theorem irreducible : Irreducible params.poly := by
  have nz := params.monic_poly.ne_zero
  apply irreducible_of_rabin_prime_degree (ZMod.card KoalaBear.fieldSize) (by decide : Nat.Prime 7)
    params.natDegree_poly
  · exact dvd_X_pow_sub_X_of_runChain denotes nz Certificate.trace_ok Certificate.trace_exp
  · exact isCoprime_X_pow_sub_X_of_runChain denotes nz frob_ok frob_exp
      (w := Certificate.w) (u := Certificate.u) (v := Certificate.v) (by rfl) (by rfl)

instance : Fact (Irreducible params.poly) := ⟨irreducible⟩

instance : Fact (Nat.card KoalaBear.Field = params.q) :=
  ⟨by rw [Nat.card_eq_fintype_card]; exact ZMod.card _⟩

/-- Executable field of coefficients for released cumulative sums. -/
abbrev K := Ext params

end SP1Clean.Septic
