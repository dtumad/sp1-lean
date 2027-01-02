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
  let flags := #v[f0, f1, f2, f3, f4, f5, f6, f7]
  have binary (i : Fin 8) : flags[i] = 0 ∨ flags[i] = 1 := by
    fin_cases i
    exacts [b0, b1, b2, b3, b4, b5, b6, b7]
  have small : Fintype.card (Fin 8) < p := by
    rw [Fintype.card_fin]
    exact lt_of_limb_bound (by decide)
  have total := val_sum_of_bool (fun i : Fin 8 => flags[i]) small binary
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add] at total
  exact total.symm.trans ((ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mpr hsum)

end SP1Clean.DivRemChip

namespace SP1Clean.DivRemCore

variable {p : ℕ} [Fact p.Prime]

/-- A total canonical weight of one determines a unique committed case. -/
theorem selection_of_flags {cols : DivRemChip.Columns (ZMod p)}
    (hsum : cols.is_div.val + cols.is_divu.val + cols.is_rem.val + cols.is_remu.val
      + cols.is_divw.val + cols.is_remw.val + cols.is_divuw.val + cols.is_remuw.val = 1) :
    ∃ case, DivRemContract.Selected cols case := by
  let ops : Finset DivRemContract.Case :=
    {.div, .divu, .rem, .remu, .divw, .remw, .divuw, .remuw}
  let : Fintype DivRemContract.Case := ⟨ops, by intro c; cases c <;> simp [ops]⟩
  refine oneHot_of_sum_val_eq_one (fun c : DivRemContract.Case => c.flag cols) ?_
  change ∑ c ∈ ops, (c.flag cols).val = 1
  simpa [ops, DivRemContract.Case.flag, ← Nat.add_assoc] using hsum

end SP1Clean.DivRemCore
