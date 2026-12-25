module

public import ToClean.Gadgets.PrefixMask
public import ToClean.Circuit.AssertionList
public import Clean.Gadgets.Equality
public import Mathlib.Data.Nat.Log

/-! # Exact power-of-two padding at a public capacity

A Clean static table needs both the real-row prefix and its padded height
when a single public layout supports several private table lengths.
At index zero the table is always occupied. At every positive index i, the
physical mask copies the eligible bit at the largest power of two below or
equal to i. One extra equality at the public capacity excludes a truncated
final power-of-two block. All indices are independent of the private length.
-/

@[expose] public section

open Clean

namespace Gadgets.TablePadding
open Circuit

variable {m : Nat} {F : Type} [FiniteField F]

/-- Physical occupancy flags and the prefix of real rows. -/
abbrev Masks (m : Nat) := ProvablePair (fields m) (fields m)

/-- Read an occupancy bit, with a zero sentinel beyond the last slot. -/
def flag {R : Type} [Zero R] (bits : Vector R m) (i : Nat) : R :=
  if h : i < m then bits[i] else 0

/-- Occupancy of the padded table, read directly from the prefix of real rows. -/
def expected {R : Type} [Zero R] [One R] (bits : Vector R m) (i : Nat) : R :=
  if i = 0 then 1 else flag bits (2 ^ Nat.log 2 i)

private theorem eval_flag (env : Environment F) (bits : Var (fields m) F) (i : Nat) :
    env (flag bits i) = flag (eval env bits) i := by
  unfold flag
  split <;> simp only [circuit_norm]

private theorem eval_expected (env : Environment F) (bits : Var (fields m) F) (i : Nat) :
    env (expected bits i) = expected (eval env bits) i := by
  unfold expected
  split <;> simp only [circuit_norm, eval_flag]

private def check (m i : Nat) : FormalAssertion F (Masks m) where
  main x := assertZero (flag x.1 i - expected x.2 i)
  Spec x := flag x.1 i = expected x.2 i
  soundness := by
    circuit_proof_start [eval_flag, eval_expected, sub_eq_zero]
    subst input
    exact h_holds
  completeness := by
    circuit_proof_start [eval_flag, eval_expected, sub_eq_zero]
    subst input
    exact h_spec

/-- Check the real-row prefix and all occupancy equalities, including the sentinel. -/
@[no_expose] def circuit (m : Nat) : FormalAssertion F (Masks m) :=
  ((Gadgets.PrefixMask.circuit m).contramap (J := Masks m) Prod.snd Prod.snd
    (fun _ _ => by simp only [circuit_norm])).conjunction
    (FormalAssertion.all (List.ofFn fun i : Fin (m+1) => check m i.val))

theorem assumptions (x : Masks m F) : (circuit m).Assumptions x := by
  refine ⟨trivial, ?_⟩
  simp only [FormalAssertion.all_assumptions, List.forall_mem_ofFn_iff]
  exact fun _ => trivial

private theorem padded (i n : Nat) (positive : i ≠ 0) :
    i < 2 ^ Nat.clog 2 n ↔ 2 ^ Nat.log 2 i < n := by
  rw [← Nat.log_lt_iff_lt_pow (by decide : 1 < 2) positive, Nat.lt_clog_iff_pow_lt (by decide)]

private theorem at_flag (v : Vector F m) (k : Nat) (fit : k ≤ m)
    (bits : ∀ i : Fin m, v[i.val] = if i.val < k then 1 else 0) (j : Nat) :
    flag v j = if j < k then 1 else 0 := by
  rw [flag]
  split
  · next h => exact bits ⟨j, h⟩
  · exact (ite_eq_right (by omega)).symm

/-- The real length determines the complete padded flag vector. No field
counter or comparison with a secret height is required. -/
theorem circuit_spec (x : Masks m F) :
    (circuit m).Spec x ↔ ∃ n ≤ m,
      (∀ i : Fin m, x.2[i.val] = if i.val < n then 1 else 0) ∧
      2 ^ Nat.clog 2 n ≤ m ∧ (∀ i : Fin m, x.1[i.val] = if i.val < 2 ^ Nat.clog 2 n then 1 else 0) := by
  have spec : (circuit m).Spec x ↔ (Gadgets.PrefixMask.circuit m).Spec x.2 ∧
      ∀ i : Fin (m+1), flag x.1 i.val = if i.val = 0 then 1 else flag x.2 (2 ^ Nat.log 2 i.val) := by
    simp only [circuit, FormalAssertion.conjunction, FormalAssertion.all_spec, List.forall_mem_ofFn_iff]
    rfl
  have rhs (n : Nat) (fit : n ≤ m) (bits : ∀ i : Fin m, x.2[i.val] = if i.val < n then 1 else 0) (i : Nat) :
      (if i = 0 then 1 else flag x.2 (2 ^ Nat.log 2 i)) =
        if i < 2 ^ Nat.clog 2 n then 1 else 0 := by
    by_cases zero : i = 0
    · simp [zero]
    · simp only [ite_eq_right zero, at_flag _ n fit bits, padded _ _ zero]
  rw [spec]
  constructor
  · rintro ⟨⟨n, fit, bits⟩, checks⟩
    refine ⟨n, fit, bits, ?_, ?_⟩
    · have last := checks ⟨m, by omega⟩
      rw [rhs _ fit bits] at last
      by_contra! small
      simp [flag, small] at last
    · intro i
      have h := checks i.castSucc
      rw [rhs _ fit bits] at h
      simpa only [Fin.val_castSucc, flag, dite_eq_left i.isLt] using h
  · rintro ⟨n, fit, bits, pad, flags⟩
    refine ⟨⟨n, fit, bits⟩, fun i => ?_⟩
    rw [rhs _ fit bits, at_flag _ _ pad flags]

/-- The list representation used in row recurrences. -/
theorem prefix_eq (mask : Vector F m) {k : Nat} (hk : k ≤ m)
    (entries : ∀ i : Fin m, mask[i.val] = if i.val < k then 1 else 0) :
    mask.toList = List.replicate k 1 ++ List.replicate (m - k) 0 := by
  apply List.ext_getElem
  · simp [hk]
  · intro i left right
    have inside : i < m := by simpa using left
    have mi : mask[i] = if i < k then 1 else 0 := entries ⟨i, inside⟩
    rw [Vector.getElem_toList, mi, List.getElem_append]
    by_cases h : i < k <;> simp [h]

/-- A fixed family of field equations. The final index is an overflow
sentinel, so a padded suffix cannot extend beyond the public capacity. -/
def Equations (x : Masks m F) : Prop :=
  (∀ i : Fin m, x.2[i.val] * (x.2[i.val] - 1) = 0) ∧
    (∀ i : Fin (m - 1), x.2[i.val + 1] * (1 - x.2[i.val]) = 0) ∧
    ∀ i : Fin (m + 1), flag x.1 i.val - expected x.2 i.val = 0

theorem equations_iff (x : Masks m F) : Equations x ↔ (circuit m).Spec x := by
  have prefixTest :
      ((∀ i : Fin m, x.2[i.val] * (x.2[i.val] - 1) = 0) ∧
      ∀ i : Fin (m - 1), x.2[i.val + 1] * (1 - x.2[i.val]) = 0) ↔
        (Gadgets.PrefixMask.circuit m).Spec x.2 := by
    constructor
    · rintro ⟨binary, step⟩
      exact Gadgets.PrefixMask.of_constraints (fun i => x.2[i.val])
        (fun i => IsBool.iff_mul_sub_one.mpr (binary i)) step
    · rintro ⟨k, _, flags⟩
      change ∀ i : Fin m, x.2[i.val] = if i.val < k then 1 else 0 at flags
      constructor
      · intro i
        rw [flags i]
        split <;> simp
      · intro i
        rw [flags ⟨i.val + 1, by omega⟩, flags ⟨i.val, by omega⟩]
        split <;> split <;> simp_all
        omega
  rw [Equations, ← and_assoc, prefixTest]
  simp only [sub_eq_zero, circuit, FormalAssertion.conjunction, FormalAssertion.all_spec, List.forall_mem_ofFn_iff]
  rfl

/-- The equations characterize exactly the canonical padded length. -/
theorem equations_spec (x : Masks m F) :
    Equations x ↔ ∃ n ≤ m,
      (∀ i : Fin m, x.2[i.val] = if i.val < n then 1 else 0) ∧
      2 ^ Nat.clog 2 n ≤ m ∧ (∀ i : Fin m, x.1[i.val] = if i.val < 2 ^ Nat.clog 2 n then 1 else 0) :=
  (equations_iff x).trans (circuit_spec x)

end Gadgets.TablePadding
