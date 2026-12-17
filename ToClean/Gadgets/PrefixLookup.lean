module

public import ToClean.Gadgets.PrefixMask
public import ToClean.Circuit.ExpressionSum

/-! # Reading a public function at a private prefix length

Adjacent differences give a linear expression in the checked occupancy bits.
Each output limb can use its own function of the natural length even when the
public allocation exceeds the characteristic of the circuit field.
-/

@[expose] public section

open Clean

namespace Gadgets.PrefixMask
open Circuit
variable {F : Type} [FiniteField F] {n : Nat}

/-- Evaluate a public table on the occupied length using its successive increments. -/
def select (f : Nat → F) (mask : Vector F n) : F :=
  f 0 + ∑ i : Fin n, mask[i] * (f (i.val+1) - f i.val)

/-- Wire the same linear expression with coefficients fixed at setup. -/
def selectExpr (f : Nat → F) (mask : Var (fields n) F) : Expression F :=
  .const (f 0) + Expression.sum (Vector.ofFn fun i : Fin n =>
    mask[i] * .const (f (i.val+1) - f i.val))

theorem eval_selectExpr (env : Environment F) (f : Nat → F) (mask : Var (fields n) F) :
    env (selectExpr f mask) = select f (eval env mask) := by
  simp only [selectExpr, select, circuit_norm, Vector.getElem_ofFn, ProvableType.Clean.getElem_eval_fields]

/-- Prefix activity telescopes up to the exact private index, including zero and capacity. -/
theorem select_eq {k : Nat} (f : Nat → F) (mask : Vector F n) (bound : k ≤ n)
    (entries : ∀ i : Fin n, mask[i] = if i.val < k then 1 else 0) :
    select f mask = f k := by
  unfold select
  simp_rw [entries, ite_mul, one_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f (i+1) - f i else 0)]
  rw [← Finset.sum_filter]
  have within : (Finset.range n).filter (· < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [within, Finset.sum_range_sub]
  abel

end Gadgets.PrefixMask
