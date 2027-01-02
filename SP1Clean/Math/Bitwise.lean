module

public import Mathlib.Data.ZMod.Basic
public import SP1Clean.Math.FieldBounds

/-! # Byte-level bitwise foundations

The byte operation uses SP1's opcode numbering. Its result stays in range
for every byte input. The word-level readout uses the same little-endian
packing as memory in `SP1Clean.Math.ByteWord`.
-/

@[expose] public section

namespace SP1Clean

variable {p : ℕ}

/-! ## `256` as a field constant (`ZMod p`, `Fact (2 ^ 17 < p)`) -/

@[simp] lemma val_256_zmod_p [Fact (2 ^ 17 < p)] : (256 : ZMod p).val = 256 :=
  ZMod.val_natCast_of_lt (lt_of_limb_bound (k := 256) (by decide))

lemma val_256_ne_zero [Fact (2 ^ 17 < p)] : (256 : ZMod p) ≠ 0 := by
  simp [← ZMod.val_eq_zero, val_256_zmod_p]

/-! ## The byte operation (AND=0, OR=1, XOR=2) -/

/-- Per-byte bitwise op, opcode-indexed (AND=0, OR=1, XOR=2). Matches SP1's
`ByteOpcode.{AND,OR,XOR}.toNat`. -/
def byteOp (op a b : ℕ) : ℕ :=
  if op = 0 then a &&& b else if op = 1 then a ||| b else a ^^^ b

/-- The byte op of two bytes is a byte. -/
lemma byteOp_lt256 (op a b : ℕ) (ha : a < 256) (hb : b < 256) :
    byteOp op a b < 256 := by
  unfold byteOp
  split_ifs
  · exact Nat.and_lt_two_pow (n := 8) a hb
  · exact Nat.or_lt_two_pow (n := 8) ha hb
  · exact Nat.xor_lt_two_pow (n := 8) ha hb

@[simp] lemma byteOp_zero (a b : ℕ) : byteOp 0 a b = a &&& b := rfl
@[simp] lemma byteOp_one (a b : ℕ) : byteOp 1 a b = a ||| b := rfl
@[simp] lemma byteOp_two (a b : ℕ) : byteOp 2 a b = a ^^^ b := rfl

/-- Value of a byte-pair limb: `(lo + hi·256).val = lo.val + hi.val·256` for bytes. -/
lemma val_lo_add_hi [Fact (2 ^ 17 < p)] {lo hi : ZMod p}
    (hlo : lo.val < 256) (hhi : hi.val < 256) :
    (lo + hi * 256).val = lo.val + hi.val * 256 := by
  have hp : 2 ^ 17 < p := Fact.out
  have hmul : (hi * 256 : ZMod p).val = hi.val * 256 := by
    rw [ZMod.val_mul, val_256_zmod_p, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add_of_lt (by rw [hmul]; omega), hmul]

end SP1Clean
