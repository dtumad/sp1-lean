module

public import SP1Clean.Math.Word
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Shared `.val`-bridge and bound lemmas for the shift within-byte proofs

Common to `srl_within_byte_shift*` (`Proofs/Chips/ShiftRightChip/Core.lean`) and
`sll_within_byte_shift*` (`Proofs/Chips/ShiftLeftChip/Core.lean`). Proving each fact once collapses
the ~100 `nlinarith` call sites to `exact`/one-liners. This is the opaque-helper pattern documented
in `docs/agents/proof-patterns.md`.

The arithmetic lemmas use the 16-bit limb decomposition radices `M`, `N` with `M * N = 65536`. -/

@[expose] public section

namespace SP1Clean.ShiftBounds
open SP1Clean

variable {p : ℕ} [Fact (2 ^ 17 < p)]

/-- The four low bits of the shift count give the displacement within a 16-bit limb.
Both chips use this expression and its complement to size their Byte lookups. -/
def withinLimb (bits : Vector (ZMod p) 6) : ZMod p :=
  bits[0] * 1 + bits[1] * 2 + bits[2] * 4 + bits[3] * 8

omit [Fact (2 ^ 17 < p)] in
/-- Express the lookup width in the natural-cast form used by the power lemmas. -/
lemma cb4sum_natCast {b0 b1 b2 b3 : ZMod p} :
    b0 * 1 + b1 * 2 + b2 * 4 + b3 * 8 =
      b0 + b1 * ((2 : ℕ) : ZMod p) + b2 * ((4 : ℕ) : ZMod p) + b3 * 8 := by
  push_cast
  ring

/-- Word shifts ignore bit five. The selector equations kill every limb offset
except the one given by bit four, so the active selector is one. -/
lemma wordSelector [Fact p.Prime] {b s0 s1 s2 s3 : ZMod p}
    (bit : b = 0 ∨ b = 1)
    (h0 : s0 * (b - 0) = 0) (h1 : s1 * (b - 1) = 0)
    (h2 : s2 * (b - 2) = 0) (h3 : s3 * (b - 3) = 0)
    (total : s0 + s1 + s2 + s3 = 1) :
    (b = 0 ∧ s0 = 1) ∨ (b = 1 ∧ s1 = 1) := by
  have inactive {s x k : ZMod p} (hs : s * (x - k) = 0) (hk : x.val ≠ k.val) : s = 0 := by
    have h : x - k ≠ 0 := sub_ne_zero.mpr (fun e => hk (congrArg ZMod.val e))
    exact mul_right_cancel₀ h (by rw [hs, zero_mul])
  rcases bit with hb | hb
  · rw [hb] at h1 h2 h3
    rw [inactive h1 (by simp), inactive h2 (by simp), inactive h3 (by simp)] at total
    exact Or.inl ⟨hb, by simpa only [add_zero] using total⟩
  · rw [hb] at h0 h2 h3
    rw [inactive h0 (by simp), inactive h2 (by simp), inactive h3 (by simp)] at total
    exact Or.inr ⟨hb, by simpa only [zero_add, add_zero] using total⟩

/-- Replicating a bit across a limb gives a 16-bit value. -/
lemma signFill_lt [NeZero p] {b : ZMod p} (hb : b = 0 ∨ b = 1) :
    (b * 65535).val < 2 ^ 16 := by
  rcases hb with h | h
  · rw [h, zero_mul, ZMod.val_zero]; norm_num
  · rw [h, one_mul, val_65535_zmod_p]; norm_num

/-- A factor of `65536` is at most `65536`. -/
private lemma factor_le {M N : ℕ} (h_MN : M * N = 65536) : M ≤ 65536 :=
  Nat.le_of_dvd (by norm_num) ⟨N, h_MN.symm⟩

/-- `M * N = 65536 ⟹ 0 < N` (a zero factor would make the product zero). -/
lemma N_pos {M N : ℕ} (h_MN : M * N = 65536) : 0 < N :=
  Nat.pos_of_ne_zero fun h => by simp [h] at h_MN

/-- `M * N = 65536 ⟹ N < p` (since `N ≤ 65536 < 2^17 < p`). -/
lemma N_lt_p {M N : ℕ} (h_MN : M * N = 65536) : N < p := by
  have hp : 2 ^ 17 < p := Fact.out
  have hN : N ≤ 65536 := factor_le (by rw [Nat.mul_comm]; exact h_MN)
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  omega

/-- Product `.val` bridge: `(a * v).val = a.val * M` when `v.val = M` and `a.val < N`. -/
lemma mul_v_val {M N : ℕ} {a v : ZMod p} (h_MN : M * N = 65536)
    (h_v : v.val = M) (h_a : a.val < N) : (a * v).val = a.val * M := by
  have hp : 2 ^ 17 < p := Fact.out
  rw [ZMod.val_mul_of_lt, h_v]
  rw [h_v]; nlinarith [h_a, h_MN]

/-- Product `.val` bridge: `(a * ↑N).val = a.val * N` when `a.val < M`. -/
lemma mul_N_val {M N : ℕ} {a : ZMod p} (h_MN : M * N = 65536)
    (h_a : a.val < M) : (a * ((N : ℕ) : ZMod p)).val = a.val * N :=
  mul_v_val (M := N) (N := M) (by rw [Nat.mul_comm]; exact h_MN)
    (ZMod.val_natCast_of_lt (N_lt_p h_MN)) h_a

/-- Low·high recombination `.val`: `(hl + ll * v).val = hl.val + ll.val * M`. -/
lemma lo_hi_val {M N : ℕ} {hl ll v : ZMod p} (h_MN : M * N = 65536)
    (h_v : v.val = M) (h_hl : hl.val < M) (h_ll : ll.val < N) :
    (hl + ll * v).val = hl.val + ll.val * M := by
  have hp : 2 ^ 17 < p := Fact.out
  have h_mul := mul_v_val h_MN h_v h_ll
  rw [ZMod.val_add_of_lt]
  · rw [h_mul]
  · rw [h_mul]; nlinarith [h_hl, h_ll, h_MN]

/-- Low·high recombination `.val`, product-first: `(ll * v + hl).val = ll.val * M + hl.val`.
`ShiftLeftCore` limb order (product then carry-in), vs. `lo_hi_val`'s `hl + ll * v`. -/
lemma mul_v_add_val {M N : ℕ} {hl ll v : ZMod p} (h_MN : M * N = 65536)
    (h_v : v.val = M) (h_ll : ll.val < N) (h_hl : hl.val < M) :
    (ll * v + hl).val = ll.val * M + hl.val := by
  rw [add_comm (ll * v) hl, lo_hi_val h_MN h_v h_hl h_ll, Nat.add_comm]

/-- High·low recombination `.val`: `(hl * ↑N + ll).val = hl.val * N + ll.val`. -/
lemma hi_lo_val {M N : ℕ} {hl ll : ZMod p} (h_MN : M * N = 65536)
    (h_hl : hl.val < M) (h_ll : ll.val < N) :
    (hl * ((N : ℕ) : ZMod p) + ll).val = hl.val * N + ll.val :=
  mul_v_add_val (M := N) (N := M) (by rw [Nat.mul_comm]; exact h_MN)
    (ZMod.val_natCast_of_lt (N_lt_p h_MN)) h_hl h_ll

/-- `a < M → b < N → a * N + b < 65536`. -/
lemma hi_lo_lt {M N a b : ℕ} (h_MN : M * N = 65536) (ha : a < M) (hb : b < N) :
    a * N + b < 65536 := by nlinarith [ha, hb, h_MN]

/-- `a < M → b < N → a + b * M < 65536`. -/
lemma lo_hi_lt {M N a b : ℕ} (h_MN : M * N = 65536) (ha : a < M) (hb : b < N) :
    a + b * M < 65536 := by nlinarith [ha, hb, h_MN]

/-- `a < M → a < 65536` (since `M ≤ M * N = 65536`). -/
lemma lt_65536_of_lt_M {M N a : ℕ} (h_MN : M * N = 65536) (ha : a < M) : a < 65536 :=
  lt_of_lt_of_le ha (factor_le h_MN)

end SP1Clean.ShiftBounds
