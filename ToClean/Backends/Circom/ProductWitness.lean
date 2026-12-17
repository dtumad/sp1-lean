/-
Authors: Devon Tuma
-/
module

public import Clean.Backends.Circom.R1CSSoundness
public import Clean.Circuit.WitnessGeneration

/-! # Computing the intermediate signals of a Clean R1CS witness

Clean proves existence of a satisfying function on signal numbers. This evaluator
constructs the finite array used by consumers. A defining row can have the form
`A · B = C + k`, where `k` is the next wire and every term of `A`, `B` and `C`
is already available. A check on existing wires allocates nothing. This separation
lets a caller generate a witness even for an input that fails an assertion.

The evaluator follows the original rows of `processOps` in allocation order, before
the O0 exporter deduplicates them. `ProductLayout` proves their order and connects
the computed assignment to Clean's semantic completeness theorem.
-/

@[expose] public section

namespace Backends.Circom.ProductWitness

open Clean

variable {F : Type} [FiniteField F]

/-- Read an array as a signal assignment. Compiled rows only read allocated positions. -/
def read (signals : Array F) (i : ℕ) : F := signals[i]?.getD 0

/-- Every signal in the supplied prefix has the same value in the extension. -/
def Extends (first last : Array F) : Prop := ∀ i (h : i < first.size), last[i]? = some first[i]

omit [FiniteField F] in
private theorem Extends.push {a b : Array F} (h : Extends a b) (x : F) : Extends a (b.push x) := by
  intro i hi
  obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp (h i hi)
  rw [Array.getElem?_push_lt lt, eq]

/-- Executable form of Clean's `LCBelow`. -/
def below (n : ℕ) (lc : LinComb F) : Bool := lc.all fun t => t.1 < n

omit [FiniteField F] in
theorem below_eq_true {n : ℕ} {lc : LinComb F} : below n lc = true ↔ LCBelow n lc := by
  simp only [below, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i c mem => h (i, c) mem, fun h t mem => h t.1 t.2 mem⟩

/-- Skip an assertion on existing signals or solve for a fresh unit-coefficient wire.
Reject missing operands, gaps in the numbering and malformed definitions. -/
def applyRow? (signals : Array F) (row : Constraint F) : Option (Array F) :=
  let (l, r, out) := row
  let n := signals.size
  if below n l && below n r then
    if below n out then some signals
    else if out.getLast? = some (n, 1) ∧ below n out.dropLast then
      let w := read signals
      some (signals.push (evalLC w l * evalLC w r - evalLC w out.dropLast))
    else none
  else none

/-- The compiler stores the most recent row first, so the right fold sees older wires first. -/
def fill? (base : Array F) (rows : List (Constraint F)) : Option (Array F) :=
  rows.foldrM (fun row signals => applyRow? signals row) base

private theorem fill?_cons {base signals : Array F} {rows : List (Constraint F)}
    (ok : fill? base rows = some signals) (row : Constraint F) :
    fill? base (row :: rows) = applyRow? signals row := by
  unfold fill? at *
  rw [List.foldrM_cons, ok]
  rfl

/-- The compiler either emits a check at the current bound or defines exactly one
new wire. The reverse list in the state retains repeated rows and their order. -/
inductive Scheduled (base : ℕ) : FlattenState F → Prop where
  | start : Scheduled base { nextSignal := base }
  | check {s : FlattenState F} {row : Constraint F}
      (prior : Scheduled base s) (ok : ConstraintBelow s.nextSignal row) :
      Scheduled base { s with constraints := row :: s.constraints }
  | assign {s : FlattenState F} {l r c : LinComb F}
      (prior : Scheduled base s) (left : LCBelow s.nextSignal l) (right : LCBelow s.nextSignal r)
      (old : LCBelow s.nextSignal c) :
      Scheduled base
        { nextSignal := s.nextSignal + 1
          constraints := (l, r, c ++ [(s.nextSignal, 1)]) :: s.constraints }

/-- A compilation never deallocates a supplied signal. -/
theorem Scheduled.le {base : ℕ} {s : FlattenState F} (h : Scheduled base s) :
    base ≤ s.nextSignal := by
  induction h with
  | start => exact le_rfl
  | check _ _ ih => exact ih
  | assign _ _ _ _ ih => exact Nat.le_succ_of_le ih

/-- All three linear combinations of every row fit the final signal array. -/
theorem Scheduled.bounded {base : ℕ} {s : FlattenState F} (h : Scheduled base s) :
    ∀ row ∈ s.constraints, ConstraintBelow s.nextSignal row := by
  induction h with
  | start => simp
  | check _ ok ih =>
    intro row mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ ok) (ih row)
  | @assign st l r c _ left right old ih =>
    intro row mem
    have le := Nat.le_succ st.nextSignal
    rcases List.mem_cons.mp mem with rfl | earlier
    · refine ⟨lcBelow_mono le left, lcBelow_mono le right, ?_⟩
      intro i k hi
      rcases List.mem_append.mp hi with previous | fresh
      · exact (old i k previous).trans_le le
      · have eq := (Prod.mk.inj (List.mem_singleton.mp fresh)).1
        rw [eq]
        exact Nat.lt_succ_self _
    · exact constraintBelow_mono le (ih row earlier)

private theorem applyRow?_check {a : Array F} {row : Constraint F}
    (ok : ConstraintBelow a.size row) : applyRow? a row = some a := by
  rcases row with ⟨l, r, c⟩
  obtain ⟨left, right, out⟩ := ok
  simp [applyRow?, below_eq_true.mpr left, below_eq_true.mpr right, below_eq_true.mpr out]

private theorem applyRow?_assign {a : Array F} {l r c : LinComb F} (left : LCBelow a.size l)
    (right : LCBelow a.size r) (old : LCBelow a.size c) :
    applyRow? a (l, r, c ++ [(a.size, 1)]) =
      some (a.push (evalLC (read a) l * evalLC (read a) r - evalLC (read a) c)) := by
  have fresh : below a.size (c ++ [(a.size, 1)]) = false := by simp [below]
  simp [applyRow?, below_eq_true.mpr left, below_eq_true.mpr right, below_eq_true.mpr old, fresh]

private theorem agrees_push {a : Array F} {w : ℕ → F} {l r c : LinComb F}
    (left : LCBelow a.size l) (right : LCBelow a.size r) (old : LCBelow a.size c)
    (agrees : ∀ i < a.size, w i = read a i)
    (holds : Constraint.Holds w (l, r, c ++ [(a.size, 1)])) :
    let out := a.push (evalLC (read a) l * evalLC (read a) r - evalLC (read a) c)
    ∀ i < out.size, w i = read out i := by
  intro out i hi
  have bound : i ≤ a.size := Nat.le_of_lt_succ (by simpa [out] using hi)
  rcases bound.eq_or_lt with rfl | lt
  · simp only [Constraint.Holds, evalLC_append, evalLC_cons, evalLC_nil, one_mul, add_zero,
      evalLC_congr_below left agrees, evalLC_congr_below right agrees,
      evalLC_congr_below old agrees] at holds
    simp only [out, read, Array.getElem?_push_size, Option.getD_some]
    rw [eq_sub_iff_add_eq, add_comm]
    exact holds.symm
  · rw [agrees i lt]
    simp only [out, read, Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]

/-- A scheduled compilation extends any base array to exactly the compiler's signal count.
Every satisfying assignment agreeing on the base also agrees on every computed wire. -/
theorem Scheduled.fill?_complete (base : Array F) {s : FlattenState F} (h : Scheduled base.size s) :
    ∃ out, fill? base s.constraints = some out ∧ Extends base out ∧ out.size = s.nextSignal ∧
      ∀ w : ℕ → F, (∀ i < base.size, w i = read base i) →
        (∀ row ∈ s.constraints, Constraint.Holds w row) → ∀ i < out.size, w i = read out i := by
  induction h with
  | start =>
    exact ⟨base, rfl, fun _ hi => Array.getElem?_eq_getElem hi, rfl, fun _ agree _ => agree⟩
  | check _ ok ih =>
    obtain ⟨a, filled, extendsBase, size, agrees⟩ := ih
    refine ⟨a, (fill?_cons filled _).trans (applyRow?_check (size.symm ▸ ok)), extendsBase, size, ?_⟩
    exact fun w agree holds => agrees w agree (fun row mem => holds row (.tail _ mem))
  | @assign st l r c _ left right old ih =>
    obtain ⟨a, filled, extendsBase, size, agrees⟩ := ih
    rw [← size] at left right old
    let v := evalLC (read a) l * evalLC (read a) r - evalLC (read a) c
    refine ⟨a.push v, (fill?_cons filled _).trans ?_, extendsBase.push v, ?_, ?_⟩
    · rw [← size]
      exact applyRow?_assign left right old
    · exact (Array.size_push v).trans (congrArg Nat.succ size)
    · intro w agree holds
      have head : Constraint.Holds w (l, r, c ++ [(st.nextSignal, 1)]) :=
        holds _ (List.mem_cons_self ..)
      rw [← size] at head
      exact agrees_push left right old
        (agrees w agree (fun row mem => holds row (.tail _ mem))) head

/-- Compute the extension for the precise raw rows accepted by Clean's arithmetic compiler.
Unsupported operations and unresolved variable references propagate as failure. -/
def extend? (vm : VarMap) (ops : List (FlatOperation F)) (base : Array F) : Option (Array F) := do
  let (rows, next) ← (processOps vm ops { nextSignal := base.size }).toOption
  let out ← fill? base rows
  if out.size = next then some out else none

/-- Prepare an assertion with no output wires, then extend the source circuit's own witness.
The private suffix keeps the original input order. -/
def assertionAssignment? (fieldPrime numWords : ℕ) (ops : List (FlatOperation F)) (inputs : Array F)
    (data : ProverData F := .empty F) (hint : ProverHint F := .empty F)
    (numPrvInputs : ℕ := 0) : Option (Array F) := do
  let plan ← (prepareCircuitPlanFromFlat "assertionAssignment?" fieldPrime inputs.size
    [] [] ops numWords numPrvInputs).toOption
  extend? plan.vm plan.flatOps (#[1] ++ FlatOperation.witgen data hint plan.flatOps inputs)

end Backends.Circom.ProductWitness
