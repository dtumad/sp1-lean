module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Binary-field gates and BitVec comparisons

Field-generic helper lemmas for **binary (boolean) field elements** (`x = 0 ∨ x = 1`) and the two
`BitVec` order comparisons (`slt`/`ult`). These recur in the chip decision/selector proofs (Branch's
signed/unsigned branch decision, Lt's flag selectors); collected here so any chip can reuse them
rather than re-proving a private copy. Pure `ZMod p` / `BitVec` facts — no SP1-specific or circuit
dependency. -/

@[expose] public section

namespace SP1Clean

variable {p : ℕ}

/-- A boolean field element has `val ≤ 1`. -/
lemma bool_val_le [Fact p.Prime] {x : ZMod p} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with h | h <;> simp [h, ZMod.val_one]

/-- A family of binary flags smaller than the modulus has the same total weight
in the field and in the naturals. -/
lemma val_sum_of_bool {ι : Type} [Fintype ι] [Fact p.Prime] (flag : ι → ZMod p)
    (small : Fintype.card ι < p) (binary : ∀ i, flag i = 0 ∨ flag i = 1) :
    (∑ i, flag i).val = ∑ i, (flag i).val := by
  have bound : ∑ i, (flag i).val < p := by
    refine lt_of_le_of_lt ?_ small
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bool_val_le (binary i))
  simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt bound

/-- A canonical weight of one selects exactly one flag, even without a bound on
the number of flags. -/
lemma oneHot_of_sum_val_eq_one {ι : Type} [Fintype ι] [Fact p.Prime] (flag : ι → ZMod p)
    (hsum : ∑ i, (flag i).val = 1) :
    ∃ i, flag i = 1 ∧ ∀ j, j ≠ i → flag j = 0 := by
  obtain ⟨i, hi, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have unique := Finset.sum_le_one_iff.mp hsum.le
  refine ⟨i, (ZMod.val_eq_one (Fact.out : p.Prime).one_lt _).mp (unique i i hi hi nz nz).2, ?_⟩
  intro j hji
  rw [← ZMod.val_eq_zero]
  by_contra nz'
  exact hji (unique j i (Finset.mem_univ _) hi nz' nz).1

/-- A canonical residue bounded by one represents a bit. -/
lemma bool_of_val_le_one [NeZero p] {x : ZMod p} (h : x.val ≤ 1) : x = 0 ∨ x = 1 := by
  rw [← ZMod.natCast_zmod_val x]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hx | hx <;> simp [hx]

/-- Any two selectors whose joint weight is at most one have a binary sum. -/
lemma bool_add_of_val_le_one [NeZero p] {a b : ZMod p} (h : a.val + b.val ≤ 1) :
    a + b = 0 ∨ a + b = 1 :=
  bool_of_val_le_one ((ZMod.val_add_le a b).trans h)

/-- A four-way group in a one-hot selection is itself a selector. -/
lemma bool_add_four_of_val_le_one [NeZero p] {a b c d : ZMod p}
    (h : a.val + b.val + c.val + d.val ≤ 1) :
    a + b + c + d = 0 ∨ a + b + c + d = 1 := by
  apply bool_add_of_val_le_one
  have := ZMod.val_add_le a b
  have := ZMod.val_add_le (a + b) c
  omega

/-- Distinct field elements have distinct `val`s. -/
lemma val_ne [NeZero p] {x y : ZMod p} (h : x ≠ y) : x.val ≠ y.val := fun hv =>
  h (by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hv])

/-- A field element equal to `if P then 1 else 0` is `1` iff `P` holds. -/
lemma eq_one_iff_of_ite [Fact p.Prime] {x : ZMod p} {P : Prop} [Decidable P]
    (h : x = if P then 1 else 0) : x = 1 ↔ P := by
  by_cases hP : P <;> simp [h, hP]

/-- A field element equal to `1 - (if P then 1 else 0)` is `1` iff `P` fails. -/
lemma eq_one_iff_of_one_sub_ite [Fact p.Prime] {x : ZMod p} {P : Prop} [Decidable P]
    (h : x = 1 - (if P then 1 else 0)) : x = 1 ↔ ¬ P := by
  by_cases hP : P <;> simp [h, hP]

/-- A binary `x` with `x = 1 ↔ P` is `if P then 1 else 0` (completeness direction of
`eq_one_iff_of_ite`). -/
lemma bool_eq_ite_of_iff {x : ZMod p} (hx : x = 0 ∨ x = 1) {P : Prop} [Decidable P]
    (h : x = 1 ↔ P) : x = if P then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP]; exact h.mpr hP
  · rw [ite_eq_right hP]; exact hx.resolve_right fun h1 => hP (h.mp h1)

/-- A binary `x` with `x = 1 ↔ y = 0` (for binary `y`) is `1 - y`. -/
lemma bool_eq_one_sub [Fact p.Prime] {x y : ZMod p} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x = 1 ↔ y = 0) : x = 1 - y := by
  rcases hy with rfl | rfl
  · rw [sub_zero]; exact h.mpr rfl
  · rw [sub_self]; exact hx.resolve_right fun hx1 => one_ne_zero (h.mp hx1)

/-- `BitVec.slt` false as the negated signed comparison. -/
lemma slt_false_iff {w : ℕ} (x y : BitVec w) : x.slt y = false ↔ ¬ x.toInt < y.toInt := by
  simp [BitVec.slt]

/-- `BitVec.ult` false as the negated unsigned comparison. -/
lemma ult_false_iff {w : ℕ} (x y : BitVec w) : x.ult y = false ↔ ¬ x.toNat < y.toNat := by
  simp [BitVec.ult]

end SP1Clean
