module

public import CleanArkLib
import all Clean.Backends.Circom.Compile

/-! # Soundness of Clean's arithmetic expression lowering

The sparse linear form produced by the upstream flattener evaluates to the original
Clean expression whenever its emitted rank-one equations hold. Inputs use the backend's
own outputs-first signal map. Repeated variables and constant factors follow its
ordinary addition and scaling routines.
-/

@[expose] public section

namespace CleanArkLib
open Backends.Circom
variable {F : Type} [FiniteField F] {n : Nat} (z : Fin n → F)

/-- Read a signal with the same zero extension as the sparse evaluator. -/
def readSignal (i : Nat) : F := if h : i < n then z ⟨i, h⟩ else 0

private theorem eval_nil : evalLinear z [] = 0 := rfl

private theorem eval_cons (i : Nat) (c : F) (tail : List (Nat × F)) :
    evalLinear z ((i, c) :: tail) = c * readSignal z i + evalLinear z tail := by
  by_cases h : i < n <;> simp [evalLinear, readSignal, h]

private theorem eval_scale (c : F) (terms : List (Nat × F)) :
    evalLinear z (scaleLinComb c terms) = c * evalLinear z terms := by
  induction terms with
  | nil => simp [scaleLinComb, evalLinear]
  | cons t rest ih =>
    obtain ⟨j, a⟩ := t
    simp only [scaleLinComb, List.map_cons] at *
    rw [eval_cons, eval_cons]
    rw [ih]
    ring

private theorem eval_add (a b : List (Nat × F)) :
    evalLinear z (addLinCombs a b) = evalLinear z a + evalLinear z b := by
  fun_induction addLinCombs a b <;> simp_all +zetaDelta [eval_cons, eval_nil]
  case case4 =>
    rename_i c xs j d ys sum zero ih
    have eq : c = -d := eq_neg_of_add_eq_zero_left zero
    rw [eq]
    ring
  all_goals ring

private theorem eval_constant (one : readSignal z 0 = 1) (terms : List (Nat × F))
    (constant : isConstant terms = true) :
    evalLinear z terms = (terms.head?.getD (0, 0)).2 := by
  obtain ⟨c, rfl⟩ : ∃ c, terms = [(0, c)] := by
    cases terms with
    | nil => simp [isConstant] at constant
    | cons t tail =>
      obtain ⟨i, c⟩ := t
      cases i <;> cases tail <;> simp_all [isConstant]
  rw [eval_cons, one]
  simp [evalLinear]

/-- Every row equation accumulated so far holds on this assignment. -/
def equationsHold (rows : List (Constraint F)) : Prop :=
  ∀ row ∈ rows, evalLinear z row.1 * evalLinear z row.2.1 = evalLinear z row.2.2

private theorem flatten_step (vm : VarMap) (env : Environment F)
    (inputs : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    (e : Expression F) (s : FlattenState F) :
    let result := flattenExpr vm e s
    equationsHold z result.2.constraints →
      evalLinear z result.1 = e.eval env ∧ equationsHold z s.constraints := by
  induction e generalizing s with
  | var v => simp [flattenExpr, eval_cons, eval_nil, inputs, Expression.eval]
  | const c => simp [flattenExpr, eval_cons, eval_nil, one, Expression.eval]
  | add a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    specialize ha s
    specialize hb sa
    simp only [ea, eb] at ha hb
    simp only [flattenExpr, ea, eb, eval_add, Expression.eval]
    intro ok
    exact ⟨congrArg₂ (· + ·) (ha (hb ok).2).1 (hb ok).1, (ha (hb ok).2).2⟩
  | mul a b ha hb =>
    obtain ⟨la, sa, ea⟩ : ∃ la sa, flattenExpr vm a s = (la, sa) := ⟨_, _, rfl⟩
    obtain ⟨lb, sb, eb⟩ : ∃ lb sb, flattenExpr vm b sa = (lb, sb) := ⟨_, _, rfl⟩
    specialize ha s
    specialize hb sa
    simp only [ea, eb] at ha hb
    have prev (ok : equationsHold z sb.constraints) :
        evalLinear z la * evalLinear z lb = a.eval env * b.eval env ∧ equationsHold z s.constraints :=
      ⟨congrArg₂ (· * ·) (ha (hb ok).2).1 (hb ok).1, (ha (hb ok).2).2⟩
    simp only [flattenExpr, ea, eb, Expression.eval]
    split
    next scalar =>
      intro ok
      exact ⟨by rw [eval_scale, ← eval_constant z one la scalar]; exact (prev ok).1, (prev ok).2⟩
    next =>
      split
      next scalar =>
        intro ok
        exact ⟨by rw [eval_scale, ← eval_constant z one lb scalar, mul_comm]; exact (prev ok).1, (prev ok).2⟩
      next =>
        intro ok
        have head := ok _ (List.mem_cons_self ..)
        have prev' := prev (fun r hr => ok r (List.mem_cons_of_mem _ hr))
        exact ⟨head.symm.trans prev'.1, prev'.2⟩

/-- Satisfaction of the emitted equations implies correct evaluation of the flattened
expression on the assignment used by ArkLib. -/
theorem flattenExpr_sound (vm : VarMap) (env : Environment F)
    (inputs : ∀ i, readSignal z (signalOfVar vm i) = env.get i) (one : readSignal z 0 = 1)
    (e : Expression F) (s : FlattenState F) (ok : equationsHold z (flattenExpr vm e s).2.constraints) :
    evalLinear z (flattenExpr vm e s).1 = e.eval env :=
  (flatten_step z vm env inputs one e s ok).1

end CleanArkLib
