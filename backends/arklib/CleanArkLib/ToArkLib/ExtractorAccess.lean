/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Cost.Measured
public import VCVio.OracleComp.QueryTracking.DeterminedCost

/-!
# Fixed programs with charged access to their inputs

A program over `Extractor.Access` receives the input only through answers to operations.
The program, the types of the answers and the price list are fixed before any input is supplied.
An operation that costs zero must give the same answer on every input.

`Access.runWithCost` uses VCVio's writer to charge each request when the program makes it.
`Access.runWithCost_eq` identifies the recorded cost with the charge of the selected path.

`Access.path_eq_of_agree_of_charge_le` shows what the charge of a single run tells us. Any
other input agreeing on answers to operations affordable within that charge selects the same
path. In particular, a program with budget zero returns a constant.

The choice of operations still matters. A field lookup and a request for the entire witness
can each cost one in different interfaces. The budget counts declared operations only. It
excludes the work of implementing the answers and all computation between operations.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.Extractor

open PFunctor FreeM

/-- The information supplied by an operation and the price of asking for it. A free operation
can inspect its arguments, but the answer is independent of the input. -/
structure Access (Input Kind : Type) where
  /-- Operation names and their response types. -/
  ops : PFunctor.{0, 0}
  /-- The handler alone receives the runtime input. -/
  answer : Input → (op : ops.A) → ops.B op
  /-- Each operation has a fixed price in every coordinate. -/
  cost : ops.A → Kind → ℕ
  /-- No input information comes for free. -/
  zero_eq : ∀ op, cost op = 0 → ∀ x y, answer x op = answer y op

namespace Access

variable {Input Kind α β : Type} (A : Access Input Kind)

/-- Supply the input to the handler and execute the fixed program. -/
def run (code : FreeM A.ops α) (x : Input) : α :=
  (code.liftM fun op => (pure (A.answer x op) : Id _)).run

open OracleComp in
/-- Answer and charge each request in a single run. -/
def runWithCost (code : FreeM A.ops α) (x : Input) : α × (Kind → ℕ) :=
  (simulateQ ((QueryImpl.ofFn (spec := A.ops.B) (A.answer x)).withAddCost A.cost) code).runAdd

/-- The writer preserves the result and records the charge of the path selected by the input. -/
theorem runWithCost_eq (code : FreeM A.ops α) (x : Input) :
    A.runWithCost code x =
      (A.run code x, Path.charge A.cost code (Path.ofHandler (A.answer x) code)) := by
  rw [runWithCost, AddWriterT.runAdd, QueryImpl.run_simulateQ_withAddCost_id, output_ofHandler]
  rfl

/-- Every path through the fixed program fits `budget`, even if no input gives that sequence
of answers. -/
abbrev CostAtMost (code : FreeM A.ops α) (budget : Kind → ℕ) : Prop :=
  WorstCaseCostBound (spec := A.ops.B) code ⟨A.cost⟩ budget

/-- Package the program and handler using PolyFun's unrestricted interface. Its input view
determines only the answers. -/
def measured (code : FreeM A.ops α) : MeasuredProgram Input α (Kind → ℕ) where
  View := Input
  view := id
  Op := A.ops.A
  spec _ := A.ops.B
  program _ := code
  answer := A.answer
  cost := A.cost

theorem measured_run (code : FreeM A.ops α) (x : Input) : (A.measured code).run x = A.run code x :=
  rfl

variable {A} {code : FreeM A.ops α} {budget : Kind → ℕ}

theorem CostAtMost.measured (h : A.CostAtMost code budget) :
    (A.measured code).CostAtMost budget :=
  fun _ => h

/-- The recorded charge of each run fits the program's budget. -/
theorem CostAtMost.runWithCost_le (h : A.CostAtMost code budget) (x : Input) :
    (A.runWithCost code x).2 ≤ budget :=
  OracleComp.worstCaseCostBound_runAdd_withAddCost_le h (QueryImpl.ofFn (A.answer x))

theorem CostAtMost.map (h : A.CostAtMost code budget) (f : α → β) :
    A.CostAtMost (f <$> code) budget :=
  (worstCaseCostBound_map_iff (spec := A.ops.B) code f ⟨A.cost⟩ budget).mpr h

variable (A)

@[simp]
theorem run_pure (a : α) (x : Input) : A.run (pure a) x = a := rfl

@[simp]
theorem run_bind (code : FreeM A.ops α) (f : α → FreeM A.ops β) (x : Input) :
    A.run (code >>= f) x = A.run (f (A.run code x)) x := by
  simp only [run, FreeM.liftM_bind]
  rfl

@[simp]
theorem run_map (f : α → β) (code : FreeM A.ops α) (x : Input) :
    A.run (f <$> code) x = f (A.run code x) := by
  rw [← LawfulMonad.bind_pure_comp, run_bind, run_pure]

/-- An input agreeing with `x` on every individually affordable operation selects the same
path. Only the charge of the run on `x` needs a bound. -/
theorem path_eq_of_agree_of_charge_le (x y : Input)
    (h : Path.charge A.cost code (Path.ofHandler (A.answer x) code) ≤ budget)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    Path.ofHandler (A.answer x) code = Path.ofHandler (A.answer y) code := by
  refine (Path.ofHandler_eq_of_agree_positions _ _ _ ?_).symm
  intro op hop
  apply Eq.symm
  apply agree
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hop
  rw [Path.charge_eq_traceList_charge, TraceList.charge] at h
  exact (List.le_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)).trans h

/-- The same agreement suffices for the two results to coincide. -/
theorem run_eq_of_agree_of_charge_le (x y : Input)
    (h : Path.charge A.cost code (Path.ofHandler (A.answer x) code) ≤ budget)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    A.run code x = A.run code y := by
  have eq := congrArg (output code) (A.path_eq_of_agree_of_charge_le x y h agree)
  rw [output_ofHandler, output_ofHandler] at eq
  exact eq

/-- A uniform budget suffices for the comparison at any pair of inputs. -/
theorem run_eq_of_agree (h : A.CostAtMost code budget) (x y : Input)
    (agree : ∀ op, A.cost op ≤ budget → A.answer x op = A.answer y op) :
    A.run code x = A.run code y :=
  A.run_eq_of_agree_of_charge_le x y (h _) agree

/-- Every program that fits the zero budget gives the same result on every input. -/
theorem run_eq_of_zero (h : A.CostAtMost code 0) (x y : Input) :
    A.run code x = A.run code y :=
  A.run_eq_of_agree h x y fun op hop => A.zero_eq op (le_zero_iff.mp hop) x y

end Access
end Interactive.Extractor
