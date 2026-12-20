module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.BitVec

/-!
# `BitVec` lemmas to be ported upstream

Lean provides bit access, signed interpretation and arithmetic at a fixed width.
These lemmas connect those operations across width changes and expose the sign
correction as a single summand for arithmetic identities.
-/

public section

namespace BitVec

/-- Truncating `ofInt w' x` to a narrower width `w ≤ w'` is `ofInt w x`. -/
theorem extractLsb'_ofInt_eq_ofInt {x : Int} {w w' : Nat} (h : w ≤ w') :
    (BitVec.ofInt w' x).extractLsb' 0 w = BitVec.ofInt w x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  push_cast
  have hd : ((2 : Int) ^ w) ∣ ((2 : Int) ^ w') := pow_dvd_pow 2 h
  have hy : 0 ≤ x % (2 : Int) ^ w' := Int.emod_nonneg _ (by positivity)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hy
  rw [← Int.emod_emod_of_dvd x hd, hn, Int.toNat_natCast,
    show ((n : Int) % (2 : Int) ^ w) = ((n % 2 ^ w : Nat) : Int) by push_cast; rfl,
    Int.toNat_natCast]

/-- Sign-extending to `w' ≥ w` and truncating back to `w` is the identity. -/
theorem setWidth_signExtend_eq_self {w w' : Nat} {x : BitVec w} (h : w ≤ w') :
    (x.signExtend w').setWidth w = x := by
  ext i hi
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < w' by omega, BitVec.getLsbD_eq_getElem]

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
