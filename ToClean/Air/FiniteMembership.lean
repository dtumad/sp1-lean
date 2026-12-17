module

public import ToClean.Air.FiniteLookup
public import Clean.Gadgets.IsEqual

/-! # Arithmetic membership in a finite table

Clean's finite lookup witness gives the rows of a raw predicate. Comparing a query
to every full row and requiring at least one equality flag to be set implements that
predicate with arithmetic constraints. The product of the flags' complements vanishes
for any positive number of matches, including duplicates in small characteristic.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.FiniteLookup
open Circuit

variable {F : Type} [FiniteField F] [DecidableEq F]

/-- A query together with all candidate rows. -/
abbrev Input (width count : Nat) := ProvablePair (fields width) (ProvableVector (fields width) count)

/-- Vanishing of the product detects any match, including repeated candidates. -/
def noMatch (width count : Nat) (input : Var (Input width count) F) : Circuit F (Expression F) := do
  let flags ← Circuit.map input.2 fun row => Gadgets.IsEqual.circuit (α := fields width) (input.1, row)
  return Fin.foldl count (fun acc i => acc * (1 - flags[i.val])) 1

/-- One comparison per candidate. The product is zero exactly when a match exists. -/
def main (width count : Nat) (input : Var (Input width count) F) : Circuit F Unit := do
  assertZero (← noMatch width count input)

omit [DecidableEq F] in
private theorem product (n : Nat) (f : Fin n → F) :
    Fin.foldl n (fun acc i => acc * f i) 1 = ∏ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc, ih]

private theorem member {width count : Nat} (query : Vector F width) (rows : Vector (Vector F width) count) :
    (∏ j : Fin count, (1 - if query = rows[j.val] then 1 else 0 : F)) = 0 ↔ query ∈ rows.toList := by
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, List.mem_iff_getElem,
    Vector.length_toList, Vector.getElem_toList]
  constructor
  · rintro ⟨j, h⟩
    split at h
    next same => exact ⟨j.val, j.isLt, same.symm⟩
    next => simp at h
  · rintro ⟨j, bound, same⟩
    exact ⟨⟨j, bound⟩, by simp [same]⟩

/-- Arithmetic assertion that at least one complete row equals the supplied query. -/
def circuit (width count : Nat) : FormalAssertion F (Input width count) where
  main := main width count
  Spec input := input.1 ∈ input.2.toList
  soundness := by
    circuit_proof_start [noMatch, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions]
    subst input
    apply (member ..).mp
    obtain ⟨flags, checked⟩ := h_holds
    simpa [eval_foldl_mul, circuit_norm, product, Vector.getElem_mapIdx, flags] using checked
  completeness := by
    circuit_proof_start [noMatch, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions]
    subst input
    simpa [eval_foldl_mul, circuit_norm, product, Vector.getElem_mapIdx, h_env] using
      (member ..).mpr h_spec

/-- A zero-weight occurrence may carry any message. Every other field weight
requires a full matching row. The rows may be wired from private inputs. -/
def weighted (width count : Nat) : FormalAssertion F (ProvablePair (Input width count) field) where
  main x := do
    let product ← noMatch width count x.1
    assertZero (x.2 * product)
  Spec x := x.2 = 0 ∨ x.1.1 ∈ x.1.2.toList
  soundness := by
    circuit_proof_start [noMatch, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions]
    subst input
    obtain ⟨flags, checked⟩ := h_holds
    rw [mul_eq_zero] at checked
    refine checked.imp_right fun h => (member ..).mp ?_
    simpa [eval_foldl_mul, circuit_norm, product, Vector.getElem_mapIdx, flags] using h
  completeness := by
    circuit_proof_start [noMatch, Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions]
    subst input
    apply mul_eq_zero.mpr
    refine h_spec.imp_right fun h => ?_
    simpa [eval_foldl_mul, circuit_norm, product, Vector.getElem_mapIdx, h_env] using (member ..).mpr h

/-- Compile authenticated table rows as constants, leaving only the query as a circuit input. -/
def installed (table : FiniteLookup F) : FormalAssertion F (fields table.table.arity) where
  main query := assertion (circuit table.table.arity table.rows.length)
    (query, Clean.const (M := ProvableVector (fields table.table.arity) table.rows.length)
      ⟨table.rows.toArray, by simp⟩)
  Spec query := query ∈ table.rows
  soundness := by
    circuit_proof_start [circuit]
    simpa [Vector.toList] using h_holds
  completeness := by
    circuit_proof_start [circuit]
    simpa [Vector.toList] using h_spec

/-- Installing authenticated rows implements the original raw predicate at every data environment. -/
theorem installed_iff (table : FiniteLookup F) (data : Array (Vector F table.table.arity))
    (query : Vector F table.table.arity) :
    (installed table).Spec query ↔ table.table.Contains data query :=
  (table.realizes data query).symm

end Clean.Air.Flat.FiniteLookup
