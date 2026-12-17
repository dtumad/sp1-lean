/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Semantics.Specs.DivRem
import SP1Clean.Math.Gate

/-! # The eight DivRem selectors

The operation and the chip use the same canonical integer sum. Only the conversion from
the field equation needs a no-wrap bound. The choice of the instruction uses the sum alone.
-/

public section

namespace SP1Clean.DivRemChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- **One-hot flag sum.** The eight boolean variant flags summing to `1` in `ZMod p` means their `.val`s
sum to `1` over `ℕ` (no wraparound, since `8 < p`). Combined with a known active flag (`.val = 1`) this
forces every other flag to `0` — the lever that collapses the cross-variant terms in soundness. -/
lemma flags_val_sum {f0 f1 f2 f3 f4 f5 f6 f7 : ZMod p}
    (b0 : f0 = 0 ∨ f0 = 1) (b1 : f1 = 0 ∨ f1 = 1) (b2 : f2 = 0 ∨ f2 = 1) (b3 : f3 = 0 ∨ f3 = 1)
    (b4 : f4 = 0 ∨ f4 = 1) (b5 : f5 = 0 ∨ f5 = 1) (b6 : f6 = 0 ∨ f6 = 1) (b7 : f7 = 0 ∨ f7 = 1)
    (hsum : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 = 1) :
    f0.val + f1.val + f2.val + f3.val + f4.val + f5.val + f6.val + f7.val = 1 := by
  have : Fact (1 < p) := ⟨by have := Fact.out (p := 2 ^ 17 < p); omega⟩
  have hp : 8 < p := lt_of_limb_bound (by decide)
  have e0 : f0.val ≤ 1 := bool_val_le b0
  have e1 : f1.val ≤ 1 := bool_val_le b1
  have e2 : f2.val ≤ 1 := bool_val_le b2
  have e3 : f3.val ≤ 1 := bool_val_le b3
  have e4 : f4.val ≤ 1 := bool_val_le b4
  have e5 : f5.val ≤ 1 := bool_val_le b5
  have e6 : f6.val ≤ 1 := bool_val_le b6
  have e7 : f7.val ≤ 1 := bool_val_le b7
  have hlt : f0.val + f1.val + f2.val + f3.val + f4.val + f5.val + f6.val + f7.val < p := by omega
  have key : ((f0.val + f1.val + f2.val + f3.val + f4.val + f5.val + f6.val + f7.val : ℕ) : ZMod p)
      = 1 := by push_cast [ZMod.natCast_zmod_val]; linear_combination hsum
  calc f0.val + f1.val + f2.val + f3.val + f4.val + f5.val + f6.val + f7.val
      = (((f0.val + f1.val + f2.val + f3.val + f4.val + f5.val + f6.val + f7.val : ℕ) : ZMod p)).val :=
        (ZMod.val_natCast_of_lt hlt).symm
    _ = (1 : ZMod p).val := by rw [key]
    _ = 1 := ZMod.val_one p

end SP1Clean.DivRemChip

namespace SP1Clean.DivRemCore

variable {p : ℕ} [Fact p.Prime]

/-- A total canonical weight of one determines a unique committed case. -/
theorem selection_of_flags {cols : DivRemChip.Columns (ZMod p)}
    (hsum : cols.is_div.val + cols.is_divu.val + cols.is_rem.val + cols.is_remu.val
      + cols.is_divw.val + cols.is_remw.val + cols.is_divuw.val + cols.is_remuw.val = 1) :
    ∃ case, DivRemContract.Selected cols case := by
  have hcase : cols.is_div.val = 1 ∨ cols.is_divu.val = 1 ∨ cols.is_rem.val = 1 ∨
      cols.is_remu.val = 1 ∨ cols.is_divw.val = 1 ∨ cols.is_remw.val = 1 ∨
      cols.is_divuw.val = 1 ∨ cols.is_remuw.val = 1 := by omega
  rcases hcase with h | h | h | h | h | h | h | h
  · refine ⟨.div, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.divu, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.rem, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.remu, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.divw, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.remw, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.divuw, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)
  · refine ⟨.remuw, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp h, fun other hne => ?_⟩
    cases other <;> dsimp only [DivRemContract.Case.flag] <;>
      first | exact absurd rfl hne | exact (ZMod.val_eq_zero _).mp (by omega)

end SP1Clean.DivRemCore
