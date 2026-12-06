module

public import ArkLib.ProofSystem.ConstraintSystem.R1CS
public import Clean.Backends.Circom.Compile

/-! # Clean constraints as an ArkLib R1CS statement

The layout reserves signal zero for the constant one, then takes a public prefix
and a private suffix. All sparse coefficients, including repeated coordinates,
contribute to the matrix entry. Construction rejects an out-of-range signal in
any of the three linear combinations.
-/

@[expose] public section

namespace CleanArkLib

open Backends.Circom Matrix

variable {F : Type} [CommSemiring F]

/-- ArkLib dimensions for the declared circuit layout, including the constant column. -/
def size (rows publicSignals privateSignals : Nat) : R1CS.Size :=
  ⟨rows, (publicSignals + 1) + privateSignals, privateSignals, by omega⟩

/-- The public vector passed to ArkLib, with the first signal fixed to one. -/
def statement {m x w : Nat} (values : Fin x → F) : R1CS.Statement F (size m x w) :=
  fun i => Fin.cons (α := fun _ => F) 1 values (Fin.cast (by simp [R1CS.Size.n_x, size]) i)

/-- Evaluate a sparse linear combination against the assignment of all signals. -/
def evalLinear {n : Nat} (z : Fin n → F) : List (Nat × F) → F
  | [] => 0
  | (j, a) :: terms => (if h : j < n then a * z ⟨j, h⟩ else 0) + evalLinear z terms

/-- The coefficient of one matrix column, retaining all repeated terms. -/
def coefficient (column : Nat) : List (Nat × F) → F
  | [] => 0
  | (j, a) :: terms => (if j = column then a else 0) + coefficient column terms

private theorem dot_eq {n : Nat} (z : Fin n → F) (terms : List (Nat × F)) :
    (∑ j : Fin n, coefficient j.val terms * z j) = evalLinear z terms := by
  induction terms with
  | nil => simp [coefficient, evalLinear]
  | cons term terms ih =>
    obtain ⟨k, a⟩ := term
    simp only [coefficient, evalLinear, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    by_cases valid : k < n
    · let idx : Fin n := ⟨k, valid⟩
      rw [Finset.sum_eq_single idx]
      · simp [idx, valid]
      · intro j _ different
        have ne : k ≠ j.val := fun same => different (Fin.ext same.symm)
        simp [ne]
      · simp
    · have ne (j : Fin n) : k ≠ j.val := fun same => valid (same ▸ j.isLt)
      simp [ne, valid]

/-- All three forms must reference signals belonging to this layout. -/
def inRange {F : Type} (n : Nat) (rows : List (Constraint F)) : Bool :=
  rows.all fun (a, b, c) => (a ++ b ++ c).all fun term => term.1 < n

/-- Construct the three ArkLib matrices directly from Clean's generated triples. -/
def matrices {x w : Nat} (rows : List (Constraint F)) :
    (i : R1CS.MatrixIdx) → R1CS.OracleStatement F (size rows.length x w) i :=
  fun which i j =>
    let row := rows[i.val]
    coefficient j.val (match which with | .A => row.1 | .B => row.2.1 | .C => row.2.2)

/-- Check the signal bounds before exposing the matrices to an ArkLib proof system. -/
def ofConstraints? (publicSignals privateSignals : Nat) (rows : List (Constraint F)) :
    Option ((i : R1CS.MatrixIdx) → R1CS.OracleStatement F (size rows.length publicSignals privateSignals) i) :=
  if inRange (size rows.length publicSignals privateSignals).n rows then some (matrices rows) else none

/-- Acceptance by ArkLib is exactly the row equations of the original Clean triples. -/
theorem relation_iff {x w : Nat} (rows : List (Constraint F)) (publicInput : Fin x → F)
    (privateInput : Fin w → F) :
    (∃ M, ofConstraints? x w rows = some M ∧
      R1CS.relation F (size rows.length x w) (statement publicInput) M privateInput) ↔
      inRange (size rows.length x w).n rows = true ∧
      ∀ row ∈ rows, let z := R1CS.𝕫 (sz := size rows.length x w) (statement publicInput) privateInput
                    evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2 := by
  by_cases bound : inRange (size rows.length x w).n rows = true
  · simp only [ofConstraints?, bound, ↓reduceIte, Option.some.injEq, exists_eq_left', true_and]
    unfold R1CS.relation
    rw [funext_iff]
    simp only [Pi.mul_apply, Matrix.mulVec, dotProduct, matrices, dot_eq]
    constructor
    · intro h row mem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
      exact h ⟨i, hi⟩
    · exact fun h i => h _ (List.getElem_mem ..)
  · simp [ofConstraints?, bound]

/-- Evaluate the three compiled matrices against independently supplied public and private signals. -/
def check [DecidableEq F] {x w : Nat} (rows : List (Constraint F)) (publicInput : Fin x → F)
    (privateInput : Fin w → F) : Bool :=
  (ofConstraints? x w rows).any fun M =>
    let z := R1CS.𝕫 (sz := size rows.length x w) (statement publicInput) privateInput
    decide (∀ i, (M .A *ᵥ z) i * (M .B *ᵥ z) i = (M .C *ᵥ z) i)

/-- The executable decision reads exactly the same matrices and public statement as ArkLib. -/
theorem check_iff [DecidableEq F] {x w : Nat} (rows : List (Constraint F)) (publicInput : Fin x → F)
    (privateInput : Fin w → F) :
    check rows publicInput privateInput = true ↔
      ∃ M, ofConstraints? x w rows = some M ∧
        R1CS.relation F (size rows.length x w) (statement publicInput) M privateInput := by
  simp only [check, Option.any_eq_true, decide_eq_true_eq, R1CS.relation, funext_iff, Pi.mul_apply]

end CleanArkLib
