module

public import SP1Clean.Proofs.Operations.HintOccupancyPhysical
public import SP1Clean.Proofs.Operations.HintOccupancyInduction

/-! # Recovering fresh-row validity through the physical parent lookup

The parent guarantee is discharged along strict tail descent, beginning with a fixed
source row. A fresh node can therefore serve as a parent at any fanout without a
cyclic assumption about globally valid channel providers.
-/

public section

open Clean

namespace SP1Clean.HintNodeOccupancy
open Circuit Air.Flat Semantics Semantics.HintQueue
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

private theorem validity (limits : ResourceLimits) (r : Var Step (ZMod p)) (n : ℕ) (env : Environment (ZMod p))
    (checked : ((stepMain limits r).operations n).ConstraintsHold env) (parent : (eval env r).parent.Bounded) :
    (eval env r).Valid limits := by
  apply ((stepCircuit limits).spec_of_constraintsHold n env r trivial checked ?_).1
  change ∀ i ∈ ((stepMain limits r).operations n).interactions, i.Guarantees env
  rw [step_ledger]
  intro i member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · simp [circuit_norm,nodeTicket]
  · simpa [circuit_norm,channel,Step.parent] using parent
  · simp [circuit_norm]

/-- With its parent receipt checked, an active row enforces the exact fresh suffix arithmetic. -/
theorem step_valid_of_parent (limits : ResourceLimits) (env : Environment (ZMod p)) (checked : (stepComponent limits).operations.ConstraintsHold env) :
    let r := valueFromOffset (ProvablePair Step field) 0 env
    IsBool r.2 ∧ (r.2 = 1 → r.1.parent.Bounded → r.1.Valid limits) := by
  let I := ProvablePair Step field
  let input := varFromOffset I (F := ZMod p) 0
  have constraints := (Component.constraintsHold_iff _).mp checked
  have bit := Guarded.activity_of_constraints (stepCircuit limits) (stepSupported limits) input (size I) env constraints
  rw [Guarded.eval_activity] at bit
  have activeValid (active : (eval env input).2 = 1) (before : ((eval env input).1).parent.Bounded) :
      ((eval env input).1).Valid limits := by
    have enabled : env input.2 = 1 := (Guarded.eval_activity env input).trans active
    have child := Guarded.constraints_of_active (stepCircuit limits) (stepSupported limits) input (size I) env enabled constraints
    rw [CircuitType.eval_var_provablePair env input] at before ⊢
    exact validity limits input.1 _ env child before
  simpa only [input,eval_varFromOffset_valueFromOffset,I] using And.intro bit activeValid

theorem valid_via_parents {limits : ResourceLimits} {hints : List Bytes} {store : Store}
    {rows : List (Step (ZMod p))} (well : WellFormed store) (actual : ∀ r ∈ rows,r.Stored store)
    (check : ∀ r ∈ rows,r.parent.Bounded → r.Valid limits)
    (parents : ∀ r ∈ rows,(sourceTable hints).Spec r.parent ∨ ∃ q ∈ rows,q.child = r.parent) :
    ∀ r ∈ rows,r.Valid limits := by
  have atPointer (i : ℕ) : ∀ r ∈ rows, Address.toNat r.node.pointer = i → r.Valid limits := by
    induction i using Nat.strong_induction_on with
    | ind i earlier =>
      intro r member root
      apply check r member
      rcases parents r member with fixed | ⟨q,paid,matchParent⟩
      · exact (source_sound hints r.parent fixed).1
      · obtain ⟨_,_,_,found,_⟩ := actual r member
        have descending := well _ _ found
        have same := congrArg (fun rec : Receipt (ZMod p) => Address.toNat rec.pointer) matchParent
        have good := earlier _ (root ▸ descending) q paid same
        rw [← matchParent]
        exact ⟨good.1,good.2.2.countBounded,good.2.2.bytes.2.2.1⟩
  exact fun r member => atPointer _ r member rfl

end SP1Clean.HintNodeOccupancy
