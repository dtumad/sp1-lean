/-
Authors: Devon Tuma
-/
module

public import ToClean.Gadgets.PrefixLookup

/-! # Reading a public vector at a private prefix length

Clean can select a scalar from a prefix mask. A multi-limb value can use
the same checked mask for every limb. The table includes an explicit value
at length zero and one at full capacity.
-/

@[expose] public section

open Clean

namespace Gadgets.PrefixMask
open Circuit

variable {F : Type} [FiniteField F] {n m : Nat}

/-- Select every coordinate at the same private index. -/
def pick (f : Nat → fields n F) (mask : fields m F) : fields n F :=
  Vector.ofFn fun j => select (fun k => (f k)[j]) mask

/-- One linear expression per coordinate, with all coefficients fixed at setup. -/
def pickExpr (f : Nat → fields n F) (mask : Var (fields m) F) : Var (fields n) F :=
  Vector.ofFn fun j => selectExpr (fun k => (f k)[j]) mask

theorem eval_pickExpr (env : Environment F) (f : Nat → fields n F) (mask : Var (fields m) F) :
    eval env (pickExpr f mask) = pick f (eval env mask) := by
  ext j hj
  simp only [pickExpr, pick, Vector.getElem_ofFn, eval_selectExpr, circuit_norm]

theorem pick_eq {k : Nat} (f : Nat → fields n F) (mask : fields m F) (bound : k ≤ m)
    (entries : ∀ i : Fin m, mask[i] = if i.val < k then 1 else 0) :
    pick f mask = f k := by
  ext j hj
  rw [pick, Vector.getElem_ofFn]
  exact select_eq (fun i => (f i)[j]) mask bound entries

/-- A checked mask suffices without a separate witness for its length. -/
theorem pick_eq_length (f : Nat → fields n F) (mask : fields m F)
    (valid : (circuit m).Spec mask) : pick f mask = f (length mask) := by
  obtain ⟨k, bound, entries⟩ := valid
  rw [count_eq mask bound entries, pick_eq f mask bound entries]

end Gadgets.PrefixMask
