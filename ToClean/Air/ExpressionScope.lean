module

import Mathlib.Data.Option.Basic
public import Clean.Backends.Program
public import ToClean.Air.TableBuild

/-! # Physical prefix evaluation from Clean's extraction scope check

Clean rejects AIR expressions whose variable indices exceed the component width. These lemmas
give its existing `expressionBadVariable` check a semantic consequence: evaluation is unchanged
when environments agree below that width. In particular, truncating a wider physical row to the
checked prefix preserves constraints without lookups and the literal interaction ledger.

This is a proof extension to the upstream lowering check, not another expression representation
or evaluator. Lookup predicates and channel guarantees can depend on prover data and still need
their own transport proofs. Remove these lemmas when upstream supplies the corresponding evaluation theorems.
-/

@[expose] public section

open Clean

namespace Backends

variable {F : Type}

/-- Both operands of an addition must fit the physical row. -/
theorem expressionBadVariable_add (w : ℕ) (x y : Expression F) :
    expressionBadVariable w (x + y) = none ↔
      expressionBadVariable w x = none ∧ expressionBadVariable w y = none :=
  Option.orElse_eq_none _ _

/-- Both operands of a product must fit the physical row, including a disabled gate. -/
theorem expressionBadVariable_mul (w : ℕ) (x y : Expression F) :
    expressionBadVariable w (x * y) = none ↔
      expressionBadVariable w x = none ∧ expressionBadVariable w y = none :=
  Option.orElse_eq_none _ _

variable [FiniteField F]

/-- Clean represents subtraction using addition and multiplication by a constant. -/
theorem expressionBadVariable_sub (w : ℕ) (x y : Expression F) :
    expressionBadVariable w (x - y) = none ↔
      expressionBadVariable w x = none ∧ expressionBadVariable w y = none := by
  change expressionBadVariable w (x + (.const (-1) : Expression F) * y) = none ↔ _
  rw [expressionBadVariable_add, expressionBadVariable_mul]
  exact and_congr_right (fun _ => and_iff_right rfl)

/-- A guarded list of constraints fits exactly when the selector and original list fit. -/
theorem expressionsBadVariable_guard (w : ℕ) (active : Expression F) (xs : List (Expression F)) :
    expressionsBadVariable w (active * (active - 1) :: xs.map (active * ·)) = none ↔
      expressionBadVariable w active = none ∧ expressionsBadVariable w xs = none := by
  simp only [expressionsBadVariable, List.findSome?_eq_none_iff, List.forall_mem_cons,
    List.forall_mem_map, expressionBadVariable_mul, expressionBadVariable_sub]
  exact ⟨fun h => ⟨h.1.1, fun x hx => (h.2 x hx).2⟩,
    fun ⟨ha, hc⟩ => ⟨⟨ha, ha, rfl⟩, fun x hx => ⟨ha, hc x hx⟩⟩⟩


/-- A successful upstream scope check restricts evaluation to cells below the checked width. -/
theorem eval_eq_of_expressionBadVariable_eq_none {width : ℕ} {env env' : Environment F}
    (agree : ∀ index < width, env.get index = env'.get index)
    (expression : Expression F) (scope : expressionBadVariable width expression = none) :
    expression.eval env = expression.eval env' := by
  induction expression with
  | var cell =>
    simp only [expressionBadVariable] at scope
    split at scope
    next bound => exact agree cell.index bound
    next => contradiction
  | const => rfl
  | add left right ihLeft ihRight | mul left right ihLeft ihRight =>
    obtain ⟨leftScope, rightScope⟩ := (Option.orElse_eq_none
      (expressionBadVariable width left) (expressionBadVariable width right)).mp scope
    simp only [Expression.eval, ihLeft leftScope, ihRight rightScope]

/-- Prefix extraction preserves every cell the upstream scope check permits. -/
theorem eval_extract {width : ℕ} (row : Array F) (data data' : ProverData F)
    (expression : Expression F) (scope : expressionBadVariable width expression = none) :
    expression.eval (Environment.fromArray (row.extract 0 width) data') =
      expression.eval (Environment.fromArray row data) := by
  apply eval_eq_of_expressionBadVariable_eq_none (width := width) ?_ expression scope
  intro index bound
  by_cases inside : index < row.size
  · simp [bound, inside]
  · simp [bound, inside]

/-- A lookup-free component's checked assertions are preserved by physical prefix projection. -/
theorem constraints_extract {width : ℕ} {ops : Operations F} (row : Array F)
    (data data' : ProverData F) (lookups : ops.lookups = [])
    (scope : expressionsBadVariable width ops.constraints = none)
    (checked : ops.ConstraintsHold (Environment.fromArray row data)) :
    ops.ConstraintsHold (Environment.fromArray (row.extract 0 width) data') := by
  refine ⟨?_, by simp [lookups]⟩
  intro expression member
  exact (eval_extract row data data' expression
    ((List.findSome?_eq_none_iff.mp scope) expression member)).trans (checked.1 expression member)

/-- A checked interaction keeps its multiplicity and message, including disabled occurrences. -/
theorem interaction_eval_extract {width : ℕ} (row : Array F) (data data' : ProverData F)
    (interaction : AbstractInteraction F)
    (scope : expressionsBadVariable width
      (interaction.mult :: interaction.msg.toList) = none) :
    interaction.eval (Environment.fromArray (row.extract 0 width) data') =
      interaction.eval (Environment.fromArray row data) := by
  have scope := List.findSome?_eq_none_iff.mp scope
  have message : interaction.msg.map (Expression.eval (Environment.fromArray (row.extract 0 width) data')) =
      interaction.msg.map (Expression.eval (Environment.fromArray row data)) := by
    apply Vector.ext
    intro index bound
    simp only [Vector.getElem_map]
    exact eval_extract row data data' _ (scope _ (List.mem_cons_of_mem _ (by
      simpa only [Vector.mem_toList_iff] using Vector.getElem_mem (xs := interaction.msg) bound)))
  simp only [AbstractInteraction.eval, message,
    eval_extract row data data' interaction.mult (scope _ (List.mem_cons_self ..))]

end Backends
