/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Math.Word

/-! # Committing a machine word

Trace generation starts from natural numbers. Sail and the arithmetic chips use bit
vectors. Both commit the low 64 bits in four little-endian field elements. Projection
lemmas keep individual limb proofs independent of the full vector representation.
-/

public section

namespace SP1Clean.Word

variable {p : ℕ}

/-- Commit the low 64 bits, including for an unbounded input. -/
@[expose] def ofNat (n : ℕ) : Word (ZMod p) :=
  #v[((n % 2 ^ 16 : ℕ) : ZMod p), ((n / 2 ^ 16 % 2 ^ 16 : ℕ) : ZMod p),
     ((n / 2 ^ 32 % 2 ^ 16 : ℕ) : ZMod p), ((n / 2 ^ 48 % 2 ^ 16 : ℕ) : ZMod p)]

/-- The committed word of a register value or a decoded operand. -/
@[expose] def ofBitVec64 (v : BitVec 64) : Word (ZMod p) := ofNat v.toNat

theorem ofNat_toNat (value : BitVec 64) : ofNat (p := p) value.toNat = ofBitVec64 value := rfl

/-- The four limbs are exactly the slices used by the instruction decoder. -/
theorem ofBitVec64_eq_limbs (v : BitVec 64) :
    ofBitVec64 (p := p) v =
      #v[((v.extractLsb' 0 16).toNat : ZMod p), ((v.extractLsb' 16 16).toNat : ZMod p),
         ((v.extractLsb' 32 16).toNat : ZMod p), ((v.extractLsb' 48 16).toNat : ZMod p)] := by
  simp only [ofBitVec64, ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero,
    Nat.div_one]

lemma ofNat_limb0 (n : ℕ) : (ofNat (p := p) n)[0] = ((n % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma ofNat_limb1 (n : ℕ) :
    (ofNat (p := p) n)[1] = ((n / 2 ^ 16 % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma ofNat_limb2 (n : ℕ) :
    (ofNat (p := p) n)[2] = ((n / 2 ^ 32 % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma ofNat_limb3 (n : ℕ) :
    (ofNat (p := p) n)[3] = ((n / 2 ^ 48 % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma ofNat_zero : ofNat (p := p) 0 = #v[0, 0, 0, 0] := by
  simp [ofNat]

lemma ofBitVec64_zero : ofBitVec64 (p := p) 0 = #v[0, 0, 0, 0] := by
  simp [ofBitVec64, ofNat_zero]

/-- The machine commits program counters as three limbs. -/
lemma ofNat_limb3_eq_zero {n : ℕ} (h : n < 2 ^ 48) : (ofNat (p := p) n)[3] = 0 := by
  rw [ofNat_limb3, Nat.div_eq_of_lt h, Nat.zero_mod, Nat.cast_zero]

variable [Fact (2 ^ 17 < p)]

/-- Each limb fits in the field, so its natural value is the original 16-bit residue. -/
lemma val_ofNat (n i : ℕ) (hi : i < 4) :
    ((ofNat (p := p) n)[i]'hi).val = n / 2 ^ (16 * i) % 2 ^ 16 := by
  have hp : 2 ^ 17 < p := Fact.out
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [ofNat, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ] <;>
    rw [ZMod.val_natCast_of_lt (by omega)]
  omega

lemma val_ofNat_limb0 (n : ℕ) : (ofNat (p := p) n)[0].val = n % 2 ^ 16 := by
  simpa only [Nat.mul_zero, pow_zero, Nat.div_one] using val_ofNat (p := p) n 0 (by decide)

lemma val_ofNat_lt (n i : ℕ) (hi : i < 4) : ((ofNat (p := p) n)[i]'hi).val < 2 ^ 16 := by
  rw [val_ofNat n i hi]
  exact Nat.mod_lt _ (by decide)

variable [NeZero p]

lemma isU64_ofNat (n : ℕ) : isU64 (ofNat (p := p) n) :=
  isU64_of_cases (val_ofNat_lt n 0 (by decide)) (val_ofNat_lt n 1 (by decide))
    (val_ofNat_lt n 2 (by decide)) (val_ofNat_lt n 3 (by decide))

lemma isU64_ofBitVec64 (v : BitVec 64) : isU64 (ofBitVec64 (p := p) v) := isU64_ofNat v.toNat

/-- A natural input wraps at the machine width, regardless of the size of the field. -/
lemma toNat_ofNat (n : ℕ) : toNat (ofNat (p := p) n) = n % 2 ^ 64 := by
  rw [toNat_def, val_ofNat n 0 (by decide), val_ofNat n 1 (by decide),
    val_ofNat n 2 (by decide), val_ofNat n 3 (by decide)]
  omega

lemma toBitVec64_ofNat (n : ℕ) :
    toBitVec64 (ofNat (p := p) n) = BitVec.ofNat 64 n := by
  rw [toBitVec64, toNat_ofNat]
  rw [← BitVec.toNat_inj]
  simp [Nat.mod_mod_of_dvd]

lemma toNat_ofBitVec64 (v : BitVec 64) : toNat (ofBitVec64 (p := p) v) = v.toNat := by
  rw [ofBitVec64, toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

lemma toBitVec64_ofBitVec64 (v : BitVec 64) : toBitVec64 (ofBitVec64 (p := p) v) = v := by
  rw [ofBitVec64, toBitVec64_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end SP1Clean.Word
