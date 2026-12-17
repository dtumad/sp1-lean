module

public import CleanArkLib
public import ToClean.Backends.Circom.ProductLayout

/-! # Clean arithmetic plans and ArkLib R1CS

The sparse checker tests exactly Clean's satisfaction predicate together with finite
matrix bounds. Clean proves soundness of its O0 compiler. For completeness, the
ordered witness extension supplies the auxiliary signals of that same compiled plan.
Splitting the resulting array at a public input prefix preserves every signal.
-/

@[expose] public section

namespace CleanArkLib

open Clean Backends.Circom

variable {F : Type} [FiniteField F]

/-- Read a signal with the same zero extension as the sparse evaluator. -/
def readSignal {n : Nat} (z : Fin n → F) (i : Nat) : F := if h : i < n then z ⟨i, h⟩ else 0

private theorem evalLinear_eq_evalLC {n : Nat} (z : Fin n → F) (terms : LinComb F) :
    evalLinear z terms = evalLC (readSignal z) terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    obtain ⟨i, c⟩ := term
    rw [evalLinear, evalLC_cons, ih]
    by_cases h : i < n <;> simp [readSignal, h]

private theorem constant_one {m x w : Nat} (pub : Fin x → F) (wit : Fin w → F) :
    readSignal (R1CS.𝕫 (sz := size m x w) (statement pub) wit) 0 = 1 := by
  have pos : 0 < (size m x w).n := by simp only [size]; omega
  let k : Fin (size m x w).n_x := ⟨0, by simp [size, R1CS.Size.n_x]⟩
  rw [readSignal, dite_eq_left pos]
  change Fin.append (statement pub) wit (Fin.castAdd w k) = 1
  rw [Fin.append_left]
  exact Fin.cons_zero ..

/-- ArkLib's sparse decision includes the finite dimension check. Its equations are
Clean's exported constraints evaluated on the very same assignment, including wire zero. -/
theorem check_iff_sat {x w : Nat} (rows : List (Constraint F)) (pub : Fin x → F) (wit : Fin w → F) :
    check rows pub wit = true ↔
      inRange (size rows.length x w).n rows = true ∧
      Sat (readSignal (R1CS.𝕫 (sz := size rows.length x w) (statement pub) wit)) rows := by
  rw [check_iff, relation_iff]
  refine and_congr_right fun _ => ?_
  rw [Sat, and_iff_right (constant_one (m := rows.length) pub wit)]
  apply forall_congr'
  rintro ⟨a, b, c⟩
  simp only [Constraint.Holds, evalLinear_eq_evalLC]

/-- Clean's source variables read the assignment through the compiled signal map. -/
def sourceEnvironment {x w : Nat} (vm : VarMap) (m : Nat) (pub : Fin x → F) (wit : Fin w → F) : Environment F :=
  envOfWitness vm (readSignal (R1CS.𝕫 (sz := size m x w) (statement pub) wit))

variable {plan : CircuitPlan F} {cc : CompiledConstraints F}

/-- An accepting assignment satisfies the original nested operations. Successful
arithmetic lowering also rules out interactions inside their subcircuits. -/
theorem constraints_of_check {x w : Nat} (ops : Operations F) (same : plan.flatOps = ops.toFlat)
    (built : compileConstraintsFromPlan plan = .ok cc) (pub : Fin x → F) (wit : Fin w → F)
    (ok : check cc.constraints pub wit = true) :
    ops.ConstraintsHold (sourceEnvironment plan.vm cc.constraints.length pub wit) ∧
      FlatOperation.interactions ops.toFlat = [] := by
  have source := compileConstraintsFromPlan_sound built ((check_iff_sat _ pub wit).mp ok).2
  rw [same] at source
  exact ⟨Circuit.constraintsHold_toFlat_iff.mp source.1, source.2⟩

/-- An accepting ArkLib assignment gives the bundled assertion's specification at
its actual inputs under the original source assumptions. -/
theorem assertion_of_check {x w : Nat} {Input : TypeMap} [ProvableType Input]
    (c : FormalAssertion F Input) (input : Var Input F) (offset : Nat)
    (same : plan.flatOps = ((c.main input).operations offset).toFlat)
    (built : compileConstraintsFromPlan plan = .ok cc) (pub : Fin x → F) (wit : Fin w → F)
    (ok : check cc.constraints pub wit = true) :
    let env := sourceEnvironment plan.vm cc.constraints.length pub wit
    c.Assumptions (eval env input) → c.Spec (eval env input) := by
  intro env assumptions
  obtain ⟨sound, empty⟩ := constraints_of_check ((c.main input).operations offset) same built pub wit ok
  have guarantees : ((c.main input).operations offset).FullGuarantees env := by
    rw [← FlatOperation.guarantees_toFlat, FlatOperation.guarantees_iff_forall_mem, empty]
    simp
  exact (c.soundness offset env input _ rfl assumptions (Circuit.can_replace_soundness sound guarantees)).1

/-- Every row of a validated plan fits any matrix at least as wide as its export,
independently of the existence of a satisfying assignment. -/
theorem compiled_layout (valid : ValidPlan plan) (built : compileConstraintsFromPlan plan = .ok cc)
    (n : Nat) (fits : cc.nVars ≤ n) : inRange n cc.constraints = true := by
  have bounded := (ProductWitness.compileConstraintsFromPlan_layout valid built).2
  apply List.all_eq_true.mpr
  rintro ⟨a, b, c⟩ mem
  obtain ⟨left, right, result⟩ := constraintBelow_mono fits (bounded (a, b, c) mem)
  apply List.all_eq_true.mpr
  rintro ⟨i, k⟩ member
  apply decide_eq_true
  rw [List.mem_append, List.mem_append] at member
  rcases member with (ha | hb) | hc
  · exact left i k ha
  · exact right i k hb
  · exact result i k hc

private theorem read_assignment {m x w : Nat} (out : Array F)
    (dim : (size m x w).n = out.size) (one : ProductWitness.read out 0 = 1) :
    readSignal (R1CS.𝕫 (sz := size m x w)
      (statement (fun i : Fin x => out[i.val + 1]?.getD 0))
      (fun i : Fin w => out[x + i.val + 1]?.getD 0)) = ProductWitness.read out := by
  funext i
  by_cases h : i < out.size
  · have bound : i < (size m x w).n := by rwa [dim]
    rw [readSignal, dite_eq_left bound]
    apply (assignment_at (m := m) (x := x) (w := w) (fun j => out[j + 1]?.getD 0) ⟨i, bound⟩).trans
    change (if i = 0 then 1 else out[(i - 1) + 1]?.getD 0) = ProductWitness.read out i
    cases i with
    | zero => exact one.symm
    | succ i => simp [ProductWitness.read]
  · have outside : ¬ i < (size m x w).n := by rwa [dim]
    simp [readSignal, outside, ProductWitness.read, h]

/-- The ordered extension of a satisfying source assignment passes ArkLib's sparse
check at any public cut in the base array. The public values are read before extension.
Agreement with the source environment is needed only at mapped variables. -/
theorem check_of_constraints (ops : Operations F) (valid : ValidPlan plan)
    (built : compileConstraintsFromPlan plan = .ok cc) (same : plan.flatOps = ops.toFlat)
    (base : Array F) (width : base.size = 1 + plan.vm.numInputs + plan.witnessCount) (one : base[0]? = some 1)
    {env : Environment F} (agree : ∀ v sig, signalOfVar plan.vm v = .ok sig → ProductWitness.read base sig = env.get v)
    (holds : ops.ConstraintsHold env) (x : Nat) (within : x < base.size) :
    ∃ out, ProductWitness.extend? plan.vm plan.flatOps base = some out ∧ ProductWitness.Extends base out ∧
      out.size = cc.nVars ∧ check cc.constraints (fun i : Fin x => base[i.val + 1]?.getD 0)
        (fun i : Fin (out.size - (x + 1)) => out[x + i.val + 1]?.getD 0) = true := by
  have flat : FlatOperation.ConstraintsHoldFlat env plan.flatOps := by
    rw [same]
    exact Circuit.constraintsHold_toFlat_iff.mpr holds
  obtain ⟨out, filled, preserves, count, sat⟩ :=
    ProductWitness.extend_plan_satisfies valid built base width one agree flat
  refine ⟨out, filled, preserves, count, ?_⟩
  have grows : base.size ≤ out.size := by
    rw [width, count]
    exact (ProductWitness.compileConstraintsFromPlan_layout valid built).1
  have dim : (size cc.constraints.length x (out.size - (x + 1))).n = out.size := by simp only [size]; omega
  have pub : (fun i : Fin x => base[i.val + 1]?.getD 0) = (fun i : Fin x => out[i.val + 1]?.getD 0) := by
    funext i
    have bound : i.val + 1 < base.size := by omega
    simp [preserves _ bound, Array.getElem?_eq_getElem bound]
  rw [pub, check_iff_sat, read_assignment out dim sat.1]
  exact ⟨compiled_layout valid built _ (dim.trans count).symm.le, sat⟩

end CleanArkLib
