module

public import ArkLib.ProofSystem.ConstraintSystem.R1CS

/-! # Clean constraints as an ArkLib R1CS statement

The layout reserves signal zero for the constant one, then takes a public prefix
and a private suffix. All sparse coefficients, including repeated coordinates,
contribute to the matrix entry. Construction rejects an out-of-range signal in
any of the three linear combinations.
-/

@[expose] public section

namespace CleanArkLib

open Matrix

/-- The sparse coefficient lists used by Clean for the three sides of a rank-one equation. -/
abbrev SparseRow (F : Type) := List (Nat × F) × List (Nat × F) × List (Nat × F)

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
def inRange {F : Type} (n : Nat) (rows : List (SparseRow F)) : Bool :=
  rows.all fun (a, b, c) => (a ++ b ++ c).all fun term => term.1 < n

/-- Construct the three ArkLib matrices directly from Clean's generated triples. -/
def matrices {x w : Nat} (rows : List (SparseRow F)) :
    (i : R1CS.MatrixIdx) → R1CS.OracleStatement F (size rows.length x w) i :=
  fun which i j =>
    let row := rows[i.val]
    coefficient j.val (match which with | .A => row.1 | .B => row.2.1 | .C => row.2.2)

/-- Check the signal bounds before exposing the matrices to an ArkLib proof system. -/
def ofConstraints? (publicSignals privateSignals : Nat) (rows : List (SparseRow F)) :
    Option ((i : R1CS.MatrixIdx) → R1CS.OracleStatement F (size rows.length publicSignals privateSignals) i) :=
  if inRange (size rows.length publicSignals privateSignals).n rows then some (matrices rows) else none

/-- Acceptance by ArkLib is exactly the row equations of the original Clean triples. -/
theorem relation_iff {x w : Nat} (rows : List (SparseRow F)) (publicInput : Fin x → F)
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

/-- Check the sparse equations against the public prefix and the private suffix.
Iterating the stored terms avoids materializing a dense matrix for each equation. -/
def check [DecidableEq F] {x w : Nat} (rows : List (SparseRow F)) (publicInput : Fin x → F)
    (privateInput : Fin w → F) : Bool :=
  let z := R1CS.𝕫 (sz := size rows.length x w) (statement publicInput) privateInput
  inRange (size rows.length x w).n rows && rows.all fun row =>
    decide (evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2)

/-- The executable decision reads exactly the same matrices and public statement as ArkLib. -/
theorem check_iff [DecidableEq F] {x w : Nat} (rows : List (SparseRow F)) (publicInput : Fin x → F)
    (privateInput : Fin w → F) :
    check rows publicInput privateInput = true ↔
      ∃ M, ofConstraints? x w rows = some M ∧
        R1CS.relation F (size rows.length x w) (statement publicInput) M privateInput := by
  rw [relation_iff]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- Reading a single complete assignment at an arbitrary public/private cut preserves
each signal coordinate. Index zero is the implicit constant in both layouts. -/
theorem assignment_at {m x w : Nat} (values : Nat → F) (i : Fin (size m x w).n) :
    R1CS.𝕫 (sz := size m x w) (statement (fun j : Fin x => values j.val))
      (fun j : Fin w => values (x + j.val)) i = if i.val = 0 then 1 else values (i.val - 1) := by
  unfold R1CS.𝕫
  simp only [Function.comp_apply]
  by_cases left : i.val < x + 1
  · let k : Fin (size m x w).n_x := ⟨i.val, by simpa [size, R1CS.Size.n_x] using left⟩
    change Fin.append _ _ (Fin.castAdd w k) = _
    rw [Fin.append_left]
    unfold statement
    cases h : i.val with
    | zero =>
      have zero : Fin.cast (by simp [size, R1CS.Size.n_x]) k = (0 : Fin (x + 1)) := Fin.ext h
      simp [zero]
    | succ j =>
      let j' : Fin x := ⟨j, by omega⟩
      have succ : Fin.cast (by simp [size, R1CS.Size.n_x]) k = j'.succ := Fin.ext h
      rw [succ, Fin.cons_succ]
      simp [j']
  · let j : Fin w := ⟨i.val - (x + 1), by have := i.isLt; simp [size] at this; omega⟩
    have idx : Fin.cast (size m x w).n_eq_n_x_add_n_w i = Fin.natAdd (size m x w).n_x j := by
      apply Fin.ext
      change i.val = (size m x w).n_x + (i.val - (x + 1))
      simp only [R1CS.Size.n_x, size, Nat.add_sub_cancel]
      omega
    rw [idx]
    erw [Fin.append_right]
    have pos : i.val ≠ 0 := by omega
    simp only [pos, ↓reduceIte, j]
    congr 1
    omega

/-- The matrix relation on a complete assignment is invariant under moving the
public/private boundary. The verifier still chooses and checks its public prefix. -/
theorem relation_repartition {x w x' w' : Nat} (rows : List (SparseRow F)) (values : Nat → F)
    (same : x + w = x' + w') :
    (∃ M, ofConstraints? x w rows = some M ∧ R1CS.relation F (size rows.length x w)
      (statement (fun i => values i.val)) M (fun i => values (x + i.val))) ↔
    ∃ M, ofConstraints? x' w' rows = some M ∧ R1CS.relation F (size rows.length x' w')
      (statement (fun i => values i.val)) M (fun i => values (x' + i.val)) := by
  refine (relation_iff rows (fun i : Fin x => values i.val) (fun i : Fin w => values (x + i.val))).trans
    (Iff.trans ?_ (relation_iff rows (fun i : Fin x' => values i.val) (fun i : Fin w' => values (x' + i.val))).symm)
  have dim : (size rows.length x w).n = (size rows.length x' w').n := by
    simp only [size]
    omega
  have eq (terms : List (Nat × F)) :
      evalLinear (R1CS.𝕫 (sz := size rows.length x w) (statement (fun i => values i.val))
        (fun i => values (x + i.val))) terms =
      evalLinear (R1CS.𝕫 (sz := size rows.length x' w') (statement (fun i => values i.val))
        (fun i => values (x' + i.val))) terms := by
    induction terms with
    | nil => rfl
    | cons term rest ih =>
      obtain ⟨j, a⟩ := term
      simp only [evalLinear, ih]
      congr 1
      by_cases h : j < (size rows.length x w).n
      · have h' := dim ▸ h
        simp only [dite_eq_left h, dite_eq_left (show j < (size rows.length x' w').n from h')]
        exact congrArg (a * ·) ((assignment_at (m := rows.length) (x := x) (w := w) values ⟨j, h⟩).trans
          (assignment_at (m := rows.length) (x := x') (w := w') values ⟨j, h'⟩).symm)
      · have h' : ¬ j < (size rows.length x' w').n := dim ▸ h
        simp [h, h']
  apply and_congr (by rw [dim])
  apply forall₂_congr
  intro row _
  exact iff_of_eq (congrArg₂ Eq (congrArg₂ (· * ·) (eq row.1) (eq row.2.1)) (eq row.2.2))

end CleanArkLib
