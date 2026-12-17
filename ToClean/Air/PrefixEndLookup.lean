module

public import ToClean.Air.TaggedLookup
public import ToClean.Gadgets.PrefixMask

/-! # Reading a public distance from the end of a private occupied prefix

The adjacent occupancy bits mark a unique terminal row. A tagged lookup at a public
displacement authenticates the full typed row even when the private length exceeds
the characteristic of the field.
-/

@[expose] public section

open Clean

namespace Gadgets.PrefixMask
open Circuit Air.Flat
variable {F : Type} [FiniteField F] {n : Nat} {Row : TypeMap} [ProvableType Row]

/-- A zero-extended occupancy bit at a public index. -/
def flagAt {R : Type} [Zero R] (mask : Vector R n) (i : Nat) : R :=
  if h : i < n then mask[i] else 0

/-- Evaluation commutes with zero extension. -/
theorem eval_flagAt (env : Environment F) (mask : Var (fields n) F) (i : Nat) :
    env (flagAt mask i) = flagAt (eval env mask) i := by
  by_cases h : i < n <;> simp [flagAt,h,circuit_norm]

/-- A checked mask marks exactly the indices below its natural prefix length. -/
theorem flagAt_eq (mask : Vector F n) {k : Nat} (room : k ≤ n)
    (bits : ∀ i : Fin n, mask[i.val] = if i.val < k then 1 else 0) (i : Nat) :
    flagAt mask i = if i < k then 1 else 0 := by
  by_cases h : i < n
  · simp only [flagAt,dite_eq_left h]; exact bits ⟨i,h⟩
  · simp [flagAt,h,show ¬ i < k by omega]

/-- An element at public distance from the last occupied slot. The tag is the difference
of adjacent prefix flags and uses no field encoding of the private length. -/
def fromEnd (F : Type) [FiniteField F] (Row : TypeMap) [ProvableType Row] (n distance : Nat) :
    FiniteLookup.TaggedRows F (ProvablePair (fields n) (ProvableVector Row n)) Row n where
  wires x i := (x.2[i.val], flagAt x.1 (i.val+distance) - flagAt x.1 (i.val+distance+1))
  values x i := (x.2[i.val], flagAt x.1 (i.val+distance) - flagAt x.1 (i.val+distance+1))
  eval_wires env x i := by
    apply Prod.ext
    · simp only [circuit_norm]
    · simp only [circuit_norm,eval_flagAt]

/-- When the prefix is valid, only the requested occupied position can answer the lookup. -/
theorem fromEnd_contains (x : ProvablePair (fields n) (ProvableVector Row n) F) (d : Nat) (r : Row F)
    {k : Nat} (room : k ≤ n) (bits : ∀ i : Fin n, x.1[i.val] = if i.val < k then 1 else 0) :
    (fromEnd F Row n d).Contains x r ↔ ∃ i : Fin n, i.val + d + 1 = k ∧ x.2[i.val] = r := by
  have tag (i : Fin n) : flagAt x.1 (i.val+d) - flagAt x.1 (i.val+d+1) = 1 ↔ i.val+d+1 = k := by
    rw [flagAt_eq _ room bits,flagAt_eq _ room bits]
    split_ifs <;> simp_all <;> omega
  simp only [FiniteLookup.TaggedRows.Contains,fromEnd,Prod.mk.injEq,tag,and_comm]
end Gadgets.PrefixMask
