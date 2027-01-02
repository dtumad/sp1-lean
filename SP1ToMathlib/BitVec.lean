module

public import Mathlib.Data.BitVec

/-!
# `BitVec` lemmas to be ported upstream

Lean provides bit access, signed interpretation and arithmetic at a fixed width.
These lemmas connect those operations across width changes and expose the sign
correction as a single summand for arithmetic identities.
-/

public section

/-- Shifting a power of two exposes its exponent difference. This form also
works for witness expressions that express shifts without subtraction. -/
theorem Nat.two_pow_shiftRight {n k : ℕ} (h : k ≤ n) : 2 ^ n >>> k = 2 ^ (n - k) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_div h Nat.zero_lt_two]

namespace BitVec

/-- Truncating `ofInt w' x` to a narrower width `w ≤ w'` is `ofInt w x`. -/
theorem extractLsb'_ofInt_eq_ofInt {x : Int} {w w' : Nat} (h : w ≤ w') :
    (BitVec.ofInt w' x).extractLsb' 0 w = BitVec.ofInt w x := by
  rw [← BitVec.setWidth_eq_extractLsb' h, ← BitVec.signExtend_eq_setWidth_of_le _ h,
    ← BitVec.toInt_inj, BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ h,
    BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]

/-- Sign-extending to `w' ≥ w` and truncating back to `w` is the identity. -/
theorem setWidth_signExtend_eq_self {w w' : Nat} {x : BitVec w} (h : w ≤ w') :
    (x.signExtend w').setWidth w = x := by
  rw [← BitVec.signExtend_eq_setWidth_of_le _ h]
  change BitVec.ofInt w (x.signExtend w').toInt = x
  rw [BitVec.toInt_signExtend_of_le h, BitVec.ofInt_toInt]

/-- Sign extension into a wide enough destination preserves all source bits. -/
theorem signExtend_injective {m n : ℕ} (bound : m ≤ n) :
    Function.Injective (fun x : BitVec m => x.signExtend n) :=
  Function.LeftInverse.injective (g := fun v : BitVec n => v.setWidth m)
    (fun _ => setWidth_signExtend_eq_self bound)

/-- The sign bit contributes one negative power of two to the unsigned value. -/
theorem toInt_eq_toNat_sub_msb {w : ℕ} (x : BitVec w) :
    x.toInt = (x.toNat : ℤ) - (if x.msb then 2 ^ w else 0) := by
  rw [toInt_eq_msb_cond]
  split <;> simp

/-- Recover the unsigned value with the wrap correction for negative inputs. -/
theorem toNat_eq_toInt_add_cond {w : ℕ} (x : BitVec w) :
    (x.toNat : ℤ) = x.toInt + (if x.toInt < 0 then 2 ^ w else 0) := by
  have correction := toInt_eq_toNat_sub_msb x
  simp only [msb_eq_toInt, decide_eq_true_eq] at correction
  omega

/-- `srem` through the two-`Int` truncating remainder. -/
theorem ofInt_toInt_tmod_toInt {w : Nat} {x y : BitVec w} :
    BitVec.ofInt w (x.toInt.tmod y.toInt) = x.srem y := by
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

/-- The arithmetic right shift by `n` is the sign extension by `n` bits, read from bit `n` up. -/
theorem sshiftRight_eq_setWidth_extractLsb_signExtend {w : Nat} (n : Nat) (x : BitVec w) :
    x.sshiftRight n = ((x.signExtend (w + n)).extractLsb (w - 1 + n) n).setWidth w := by
  ext i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_setWidth, BitVec.getLsbD_extractLsb,
    BitVec.getLsbD_signExtend, Nat.add_sub_cancel, decide_true,
    Bool.true_and, show n + i < w + n by omega]
  split <;> simp_all <;> omega

end BitVec
