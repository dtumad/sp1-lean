module

public import SP1Clean.Semantics.Specs.Chips.Branch
import SP1Clean.Math.Gate

/-! # Branch decisions from six opcode selectors

The natural sum of the six selectors agrees with their field sum. The sum
bounds every group of selectors, even on padding rows. On an active row it
also singles out the opcode whose comparison determines the decision.

The flag order is BEQ, BNE, BLT, BGE, BLTU, BGEU. BLT and BGE select the
signed comparison. The other flags use equality or unsigned order.
-/

public section

namespace SP1Clean.BranchChip

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The six binary flags have the same total in the field and in the naturals. -/
private lemma flags_val_sum {b0 b1 b2 b3 b4 b5 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1) :
    (b0 + b1 + b2 + b3 + b4 + b5).val =
      b0.val + b1.val + b2.val + b3.val + b4.val + b5.val := by
  let flags := #v[b0, b1, b2, b3, b4, b5]
  have binary (i : Fin 6) : flags[i] = 0 ∨ flags[i] = 1 := by
    fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  have small : Fintype.card (Fin 6) < p := by
    rw [Fintype.card_fin]
    exact lt_of_limb_bound (by decide)
  have total := val_sum_of_bool (fun i : Fin 6 => flags[i]) small binary
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add] at total
  exact total

/-- Six binary flags with a binary sum have total weight at most one. -/
lemma one_hot6 {b0 b1 b2 b3 b4 b5 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (hsum : (b0 + b1 + b2 + b3 + b4 + b5) * (b0 + b1 + b2 + b3 + b4 + b5 - 1) = 0) :
    b0.val + b1.val + b2.val + b3.val + b4.val + b5.val ≤ 1 := by
  rw [← flags_val_sum h0 h1 h2 h3 h4 h5]
  exact bool_val_le (bool_of_mul_pred hsum)

/-- Six binary flags whose field sum is one form the exact disjunction used by the Branch
semantic contract. Splitting a natural sum of one leaves only the six possible active flags. -/
lemma flagsOneHot_of_sum_one {b0 b1 b2 b3 b4 b5 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (hsum : b0 + b1 + b2 + b3 + b4 + b5 = 1) :
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0) ∨
      (b1 = 1 ∧ b0 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0) ∨
      (b2 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0) ∨
      (b3 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b4 = 0 ∧ b5 = 0) ∨
      (b4 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b5 = 0) ∨
      (b5 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0) := by
  have weight := (flags_val_sum h0 h1 h2 h3 h4 h5).symm
  rw [hsum, ZMod.val_one] at weight
  clear h0 h1 h2 h3 h4 h5 hsum
  simp only [Nat.add_eq_one_iff, Nat.add_eq_zero_iff, ZMod.val_eq_zero,
    ZMod.val_eq_one (Fact.out : p.Prime).one_lt, or_and_right, and_assoc] at weight
  rcases weight with h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h <;> simp

omit [Fact (2 ^ 17 < p)] in
/-- A binary `x` with `x = 1 ↔ ¬ P` (where `bit = if P then 1 else 0`) is `1 - bit`. -/
private lemma bool_eq_one_sub_ite {x bit : ZMod p} (hx : x = 0 ∨ x = 1) {P : Prop} [Decidable P]
    (hbit : bit = if P then 1 else 0) (h : x = 1 ↔ ¬ P) : x = 1 - bit := by
  by_cases hP : P
  · rw [hbit, ite_eq_left hP, sub_self]; exact hx.resolve_right fun h1 => h.mp h1 hP
  · rw [hbit, ite_eq_right hP, sub_zero]; exact h.mpr hP

omit [Fact (2 ^ 17 < p)] in
/-- A binary `x` with `x = 1 ↔ y ≠ 0` (for binary `y`) equals `y`. -/
private lemma bool_eq_of_iff_ne {x y : ZMod p} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x = 1 ↔ y ≠ 0) : x = y := by
  rcases hy with rfl | rfl
  · exact hx.resolve_right fun h1 => h.mp h1 rfl
  · exact h.mpr one_ne_zero

/-! ## The six-way decision dispatch

`branchDecision` is the in-circuit decision expression; the two lemmas below are the dual readings of
`is_branching = branchDecision`. They take the signed-compare gadget couplings (`h_bit`/`h_eqf`/`h_eqbin`)
in exactly the form `LtOperationSigned.Spec` exposes them (after the operand-word eval bridges). -/

/-- Binary opcode selectors with zero activity are all zero. -/
lemma flags_zero_of_sum_zero {b0 b1 b2 b3 b4 b5 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (hsum : b0 + b1 + b2 + b3 + b4 + b5 = 0) :
    b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 := by
  have weight := (flags_val_sum h0 h1 h2 h3 h4 h5).symm
  rw [hsum, ZMod.val_zero] at weight
  simpa only [Nat.add_eq_zero_iff, ZMod.val_eq_zero, and_assoc] using weight

/-- Signed comparison is selected only by BLT/BGE, and only on active rows. -/
lemma signed_selector_valid {b0 b1 b2 b3 b4 b5 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (hreal : b0 + b1 + b2 + b3 + b4 + b5 = 0 ∨ b0 + b1 + b2 + b3 + b4 + b5 = 1) :
    (b2 + b3 = 0 ∨ b2 + b3 = 1) ∧
      (b0 + b1 + b2 + b3 + b4 + b5 - 1) * (b2 + b3) = 0 := by
  rcases hreal with hz | ho
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := flags_zero_of_sum_zero h0 h1 h2 h3 h4 h5 hz
    simp
  · have weight := one_hot6 h0 h1 h2 h3 h4 h5 (by rw [ho]; simp)
    exact ⟨bool_add_of_val_le_one (by omega), by rw [ho, sub_self, zero_mul]⟩

/-- Computing a decision from a binary comparison certificate produces a binary bit. -/
lemma branchDecision_binary {b0 b1 b2 b3 b4 b5 bit sum : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1) (h2 : b2 = 0 ∨ b2 = 1)
    (h3 : b3 = 0 ∨ b3 = 1) (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (hreal : b0 + b1 + b2 + b3 + b4 + b5 = 0 ∨ b0 + b1 + b2 + b3 + b4 + b5 = 1)
    (hbit : bit = 0 ∨ bit = 1) (hsum : sum = 0 ∨ sum = 1) :
    branchDecision b0 b1 b2 b3 b4 b5 bit sum = 0 ∨
      branchDecision b0 b1 b2 b3 b4 b5 bit sum = 1 := by
  have weight := one_hot6 h0 h1 h2 h3 h4 h5 (by rcases hreal with h | h <;> simp [h])
  have := ZMod.val_add_le b3 b5
  have := ZMod.val_add_le b2 b4
  rcases hbit with rfl | rfl <;> rcases hsum with rfl | rfl <;>
    simp only [branchDecision, sub_zero, sub_self, mul_zero, mul_one, zero_add, add_zero] <;>
    exact bool_add_of_val_le_one (by omega)

/-- **Soundness direction.** Given the in-circuit decision equation `br = branchDecision …`, the six
binary opcode flags (one-hot, summing to `1`), the binary `br`, and the signed-compare couplings, derive
the six per-opcode `br = 1 ↔ <RV64 condition>` biconditionals (verbatim `Semantics/Specs/Chips/Branch.lean` `Spec`
form). -/
lemma branch_conditions_of_decision_eq {rs1 rs2 : Word (ZMod p)}
    (hrs1U : Word.isU64 rs1) (hrs2U : Word.isU64 rs2)
    {b0 b1 b2 b3 b4 b5 br bit sum : ZMod p}
    (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) (hb2 : b2 = 0 ∨ b2 = 1)
    (hb3 : b3 = 0 ∨ b3 = 1) (hb4 : b4 = 0 ∨ b4 = 1) (hb5 : b5 = 0 ∨ b5 = 1)
    (hbr : br = 0 ∨ br = 1) (hone : b0 + b1 + b2 + b3 + b4 + b5 = 1)
    (h_bit : bit = if (if b2 + b3 = 1
        then (Word.toBitVec64 rs1).toInt < (Word.toBitVec64 rs2).toInt
        else Word.toNat rs1 < Word.toNat rs2) then 1 else 0)
    (h_eqf : sum = 0 ↔ Word.toBitVec64 rs1 = Word.toBitVec64 rs2)
    (hbrdec : br = branchDecision b0 b1 b2 b3 b4 b5 bit sum) :
    (b0 = 1 → (br = 1 ↔ Word.toBitVec64 rs1 = Word.toBitVec64 rs2))
      ∧ (b1 = 1 → (br = 1 ↔ Word.toBitVec64 rs1 ≠ Word.toBitVec64 rs2))
      ∧ (b2 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).slt (Word.toBitVec64 rs2) = true))
      ∧ (b3 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).slt (Word.toBitVec64 rs2) = false))
      ∧ (b4 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).ult (Word.toBitVec64 rs2) = true))
      ∧ (b5 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).ult (Word.toBitVec64 rs2) = false)) := by
  rcases flagsOneHot_of_sum_one hb0 hb1 hb2 hb3 hb4 hb5 hone with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [branchDecision, zero_mul, one_mul, zero_add, add_zero, sub_sub_cancel] at hbrdec
    simp only [zero_ne_one, false_implies, true_implies, true_and, and_true]
  · rw [hbrdec, sub_eq_self]
    exact h_eqf
  · rw [hbrdec] at hbr ⊢
    refine Iff.trans ?_ (not_congr h_eqf)
    exact ⟨fun h => h.trans_ne one_ne_zero, fun h => hbr.resolve_left h⟩
  · simp only [add_zero, ite_true] at h_bit
    rw [BitVec.slt_iff_toInt_lt]
    exact eq_one_iff_of_ite (hbrdec.trans h_bit)
  · simp only [zero_add, ite_true] at h_bit
    rw [slt_false_iff, hbrdec, h_bit]
    exact eq_one_iff_of_one_sub_ite rfl
  · simp only [zero_add, zero_ne_one, ite_false] at h_bit
    rw [BitVec.ult_iff_toNat_lt, Word.toBitVec64_toNat hrs1U, Word.toBitVec64_toNat hrs2U]
    exact eq_one_iff_of_ite (hbrdec.trans h_bit)
  · simp only [zero_add, zero_ne_one, ite_false] at h_bit
    rw [ult_false_iff, Word.toBitVec64_toNat hrs1U, Word.toBitVec64_toNat hrs2U, hbrdec, h_bit]
    exact eq_one_iff_of_one_sub_ite rfl

/-- **Completeness direction.** The dual: from the six per-opcode biconditionals (the honest-prover
contract), the one-hot binary flags, and the signed-compare couplings, reconstruct the in-circuit
decision equation `br = branchDecision …`. -/
lemma branch_decision_eq_of_conditions {rs1 rs2 : Word (ZMod p)}
    (hrs1U : Word.isU64 rs1) (hrs2U : Word.isU64 rs2)
    {b0 b1 b2 b3 b4 b5 br bit sum : ZMod p}
    (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) (hb2 : b2 = 0 ∨ b2 = 1)
    (hb3 : b3 = 0 ∨ b3 = 1) (hb4 : b4 = 0 ∨ b4 = 1) (hb5 : b5 = 0 ∨ b5 = 1)
    (hbr : br = 0 ∨ br = 1) (hone : b0 + b1 + b2 + b3 + b4 + b5 = 1)
    (h_bit : bit = if (if b2 + b3 = 1
        then (Word.toBitVec64 rs1).toInt < (Word.toBitVec64 rs2).toInt
        else Word.toNat rs1 < Word.toNat rs2) then 1 else 0)
    (h_eqf : sum = 0 ↔ Word.toBitVec64 rs1 = Word.toBitVec64 rs2)
    (h_eqbin : sum = 0 ∨ sum = 1)
    (hd0 : b0 = 1 → (br = 1 ↔ Word.toBitVec64 rs1 = Word.toBitVec64 rs2))
    (hd1 : b1 = 1 → (br = 1 ↔ Word.toBitVec64 rs1 ≠ Word.toBitVec64 rs2))
    (hd2 : b2 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).slt (Word.toBitVec64 rs2) = true))
    (hd3 : b3 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).slt (Word.toBitVec64 rs2) = false))
    (hd4 : b4 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).ult (Word.toBitVec64 rs2) = true))
    (hd5 : b5 = 1 → (br = 1 ↔ (Word.toBitVec64 rs1).ult (Word.toBitVec64 rs2) = false)) :
    br = branchDecision b0 b1 b2 b3 b4 b5 bit sum := by
  rcases flagsOneHot_of_sum_one hb0 hb1 hb2 hb3 hb4 hb5 hone with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals simp only [branchDecision, zero_mul, one_mul, zero_add, add_zero, sub_sub_cancel]
  · exact bool_eq_one_sub hbr h_eqbin ((hd0 rfl).trans h_eqf.symm)
  · exact bool_eq_of_iff_ne hbr h_eqbin ((hd1 rfl).trans (not_congr h_eqf).symm)
  · simp only [add_zero, ite_true] at h_bit
    exact (bool_eq_ite_of_iff hbr ((hd2 rfl).trans BitVec.slt_iff_toInt_lt)).trans h_bit.symm
  · simp only [zero_add, ite_true] at h_bit
    exact bool_eq_one_sub_ite hbr h_bit ((hd3 rfl).trans (slt_false_iff _ _))
  · simp only [zero_add, zero_ne_one, ite_false] at h_bit
    have hiff := (hd4 rfl).trans BitVec.ult_iff_toNat_lt
    rw [Word.toBitVec64_toNat hrs1U, Word.toBitVec64_toNat hrs2U] at hiff
    exact (bool_eq_ite_of_iff hbr hiff).trans h_bit.symm
  · simp only [zero_add, zero_ne_one, ite_false] at h_bit
    have hiff := (hd5 rfl).trans (ult_false_iff _ _)
    rw [Word.toBitVec64_toNat hrs1U, Word.toBitVec64_toNat hrs2U] at hiff
    exact bool_eq_one_sub_ite hbr h_bit hiff

end SP1Clean.BranchChip
