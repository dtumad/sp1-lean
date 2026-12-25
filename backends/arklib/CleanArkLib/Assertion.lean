/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.Flatten
import Clean.Circuit.Foundations
import ToClean.Circuit.WitnessGeneration

/-! # Honest ArkLib assignments for bundled Clean assertions

A bounded arithmetic assertion uses Clean's own array witness generator for its local
variables. The public inputs are the chosen prefix of the original typed input. -/

@[expose] public section

namespace CleanArkLib
open Clean Backends.Circom ProductWitness ProvableType
variable {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I]

/-- Compile the canonical, outputs-free operations of a typed assertion at offset zero. -/
abbrev assertionOps (c : FormalAssertion F I) : Operations F :=
  (c.main (varFromOffset I 0)).operations (ProvableType.size I)

/-- The input and ordinary local cells, before allocating intermediate products. -/
abbrev assertionWidth (c : FormalAssertion F I) : Nat := ProvableType.size I + (assertionOps c).localLength

/-- An assertion plan prepared without values or a witness. Clean checks the
variable references and produces the constraints with its default optimization level. -/
structure AssertionR1CS (c : FormalAssertion F I) where
  prime : Nat
  words : Nat
  plan : CircuitPlan F
  cc : CompiledConstraints F
  prepared : prepareCircuitPlanFromFlat "assertionAssignment?" prime (ProvableType.size I)
    [] [] (assertionOps c).toFlat words = .ok plan
  compiled : compileConstraintsFromPlan plan = .ok cc

namespace AssertionR1CS

variable {c : FormalAssertion F I} (system : AssertionR1CS c)

/-- The exact compiler output including Clean's deduplication of arithmetic rows. -/
abbrev rows : List (Constraint F) := system.cc.constraints

/-- Total length of the constant, input, local and auxiliary signal blocks. -/
abbrev signals : Nat := system.cc.nVars

/-- Prepare the verifier's matrices without receiving any input value or witness. -/
def compile (c : FormalAssertion F I) (prime words : Nat) : Except String (AssertionR1CS c) := do
  match prepared : prepareCircuitPlanFromFlat "assertionAssignment?" prime (ProvableType.size I)
      [] [] (assertionOps c).toFlat words with
  | .error err => throw err
  | .ok plan =>
    match compiled : compileConstraintsFromPlan plan with
    | .error err => throw err
    | .ok cc => return ⟨prime, words, plan, cc, prepared, compiled⟩

private theorem valid : ValidPlan system.plan :=
  (prepareCircuitPlanFromFlat_valid system.prepared).1

private theorem flatOps : system.plan.flatOps = (assertionOps c).toFlat :=
  (prepareCircuitPlanFromFlat_valid system.prepared).2.1

private theorem input_signal (i : Nat) (hi : i < ProvableType.size I) :
    signalOfVar system.plan.vm i = .ok (i + 1) :=
  (assertionPlan_layout system.prepared).2 _ (Nat.lt_add_right _ hi)

/-- The compiled matrix fits the ArkLib dimensions at any public cut. -/
theorem inRange (x : Nat) :
    CleanArkLib.inRange (size system.rows.length x (system.signals - (x + 1))).n system.rows = true := by
  apply compiled_layout system.valid system.compiled
  simp only [size, signals]
  omega

end AssertionR1CS

private theorem input_at (locals : Array F) (i : Nat) : (#[1] ++ locals)[i + 1]? = locals[i]? := by
  rw [Array.getElem?_append_right (by simp)]
  simp

/-- Product-witness generation preserves every original typed field in the output array. -/
private theorem AssertionR1CS.check_of_spec_cells {c : FormalAssertion F I} (system : AssertionR1CS c) (value : I F)
    (publicCount : Nat) (inside : publicCount ≤ ProvableType.size I)
    (assumptions : c.Assumptions value) (spec : c.Spec value) :
    ∃ out, assertionAssignment? system.prime system.words (assertionOps c).toFlat (toElements value).toArray = some out ∧
      out.size = system.signals ∧
      (∀ i : Fin (ProvableType.size I), out[i.val+1]? = some (toElements value)[i.val]) ∧
      check system.rows (fun i : Fin publicCount => (toElements value)[i.val]'(by omega))
        (fun i : Fin (out.size - (publicCount + 1)) => out[publicCount + i.val + 1]?.getD 0) = true := by
  let circuit := c.main (varFromOffset I 0)
  let ops := assertionOps c
  let width := assertionWidth c
  let input := (toElements value).toArray
  let locals := circuit.witgen (.empty F) (.empty F) input
  let base := #[1] ++ locals
  have n : input.size = ProvableType.size I := Vector.size_toArray ..
  have length : base.size = width + 1 := by
    simp only [base, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    rw [show locals.size = input.size + (circuit.operations input.size).localLength from Circuit.size_witgen .., n]
    dsimp only [width, assertionWidth, assertionOps, circuit]
    omega
  have one : base[0]? = some 1 := by simp [base]
  have holds := c.constraintsHold_of_usesLocalWitnesses (ProvableType.size I) (c.proverEnvironment value (.empty F) (.empty F))
    (varFromOffset I 0) value (c.eval_proverEnvironment ..) assumptions (c.proverEnvironment_usesLocalWitnesses ..) spec
  have env := Circuit.witgen_proverEnvironment circuit (.empty F) (.empty F) input
  have source : ops.ConstraintsHold (ProverEnvironment.fromArray locals (.empty F) (.empty F)).toEnvironment := by
    rw [show locals = circuit.witgen (.empty F) (.empty F) input from rfl, env]
    exact holds.1
  have widthEq : base.size = 1 + system.plan.vm.numInputs + system.plan.witnessCount := by
    rw [length, (prepareCircuitPlanFromFlat_valid system.prepared).2.2.1,
      (assertionPlan_layout system.prepared).1, FlatOperation.localLength_toFlat]
    dsimp only [width, assertionWidth]
    omega
  have agree : ∀ v sig, signalOfVar system.plan.vm v = .ok sig →
      read base sig = (ProverEnvironment.fromArray locals (.empty F) (.empty F)).toEnvironment.get v := by
    intro v sig lookup
    rw [assertionPlan_signal system.prepared lookup]
    exact congrArg (fun opt : Option F => opt.getD 0) (input_at locals v)
  obtain ⟨out, filled, preserved, sizeEq, accepted⟩ :=
    check_of_constraints ops system.valid system.compiled system.flatOps base widthEq one agree source publicCount
      (by rw [length]; dsimp [width, assertionWidth]; omega)
  refine ⟨out, ?_, sizeEq, ?_, ?_⟩
  · have flat := system.flatOps
    simp only [assertionAssignment?, Vector.size_toArray, system.prepared, Except.toOption,
      Option.bind_eq_bind, Option.bind_some, flat]
    simpa only [base, locals, Circuit.witgen, input, Vector.size_toArray, circuit,
      ops, assertionOps, flat] using filled
  · intro i
    have bound : i.val + 1 < base.size := by rw [length]; dsimp [width,assertionWidth]; omega
    rw [preserved _ bound,← Array.getElem?_eq_getElem bound,input_at]
    have available : i.val < locals.size := by
      change i.val < (circuit.witgen (.empty F) (.empty F) input).size
      rw [Circuit.size_witgen]; omega
    have atInput := circuit.getElem?_witgen_of_lt (.empty F) (.empty F) (by omega : i.val < input.size)
    change locals[i.val]?.getD 0 = input[i.val] at atInput
    simp only [Array.getElem?_eq_getElem available,Option.getD_some] at atInput ⊢
    exact congrArg some atInput
  · have pub : (fun i : Fin publicCount => base[i.val + 1]?.getD 0) =
        (fun i : Fin publicCount => (toElements value)[i.val]'(by omega)) := by
      funext i
      rw [input_at]
      exact circuit.getElem?_witgen_of_lt _ _ (by omega : i.val < input.size)
    rwa [pub] at accepted

/-- The actual assertion witness generator produces an accepting ArkLib assignment for
every typed input satisfying the spec. Its public prefix comes from those original inputs.
The field and all wire indices have been checked by Clean at setup. -/
theorem AssertionR1CS.check_of_spec {c : FormalAssertion F I} (system : AssertionR1CS c) (value : I F)
    (publicCount : Nat) (inside : publicCount ≤ ProvableType.size I)
    (assumptions : c.Assumptions value) (spec : c.Spec value) :
    ∃ out, assertionAssignment? system.prime system.words (assertionOps c).toFlat (toElements value).toArray = some out ∧
      out.size = system.signals ∧ check system.rows (fun i : Fin publicCount => (toElements value)[i.val]'(by omega))
        (fun i : Fin (out.size - (publicCount + 1)) => out[publicCount + i.val + 1]?.getD 0) = true := by
  obtain ⟨out,filled,count,_,checked⟩ := system.check_of_spec_cells value publicCount inside assumptions spec
  exact ⟨out,filled,count,checked⟩

private theorem read_public {m x w : Nat} (pub : Fin x → F) (wit : Fin w → F) (i : Fin x) :
    readSignal (R1CS.𝕫 (sz := size m x w) (statement pub) wit) (i.val + 1) = pub i := by
  let k : Fin (size m x w).n_x := ⟨i.val + 1, by simp [size, R1CS.Size.n_x]⟩
  have bound : i.val + 1 < (size m x w).n := by simp only [size]; omega
  rw [readSignal, dite_eq_left bound]
  change Fin.append (statement pub) wit (Fin.castAdd w k) = pub i
  rw [Fin.append_left]
  unfold statement
  have succ : Fin.cast (by simp [size, R1CS.Size.n_x]) k = i.succ := Fin.ext rfl
  rw [succ, Fin.cons_succ]

/-- The verifier sees this prefix of the assertion's input in the original field order. -/
def assertionPrefix (value : I F) {x : Nat} (inside : x ≤ ProvableType.size I) : Fin x → F :=
  fun i => (toElements value)[i.val]'(by omega)

/-- Recover the original typed input from the actual public and private R1CS coordinates. -/
def AssertionR1CS.readInput {c : FormalAssertion F I} (system : AssertionR1CS c) {x w : Nat}
    (pub : Fin x → F) (wit : Fin w → F) : I F :=
  Eval.eval (sourceEnvironment system.plan.vm system.rows.length pub wit)
    (varFromOffset I 0 : Var I F)

private theorem AssertionR1CS.eval_prefix {c : FormalAssertion F I} (system : AssertionR1CS c)
    {x w : Nat} (inside : x ≤ ProvableType.size I) (pub : Fin x → F) (wit : Fin w → F) :
    assertionPrefix (system.readInput pub wit) inside = pub := by
  funext i
  simp only [readInput, assertionPrefix, ProvableType.Clean.eval_varFromOffset,
    ProvableType.toElements_fromElements, Vector.getElem_mapRange, Nat.zero_add]
  unfold sourceEnvironment
  rw [envOfWitness_get_of_signalOfVar (system.input_signal i.val (by omega))]
  exact read_public pub wit i

/-- Check the submitted sparse assignment, then pass its decoded fields and their
proved specification to the client's executable opening check. -/
def AssertionR1CS.checkWith {c : FormalAssertion F I} (system : AssertionR1CS c)
    {x w : Nat} (pub : Fin x → F) (wit : Fin w → F)
    (domain : c.Assumptions (system.readInput pub wit))
    (opening : (value : I F) → c.Spec value → Bool) : Bool :=
  if valid : check system.rows pub wit = true then
    opening (system.readInput pub wit) (by exact assertion_of_check c (varFromOffset I 0) _ system.flatOps system.compiled pub wit valid domain)
  else false

/-- A predicate reflected by the opening callback holds on this very assignment. -/
theorem AssertionR1CS.checkWith_iff {c : FormalAssertion F I} (system : AssertionR1CS c)
    {x w : Nat} (pub : Fin x → F) (wit : Fin w → F) (domain : c.Assumptions (system.readInput pub wit))
    (opening : (value : I F) → c.Spec value → Bool) {P : Prop}
    (reflects : ∀ ok, opening (system.readInput pub wit) ok = true ↔ P) :
    system.checkWith pub wit domain opening = true ↔ check system.rows pub wit = true ∧ P := by
  unfold checkWith
  split
  · next valid => simpa only [valid,true_and] using reflects _
  · next invalid => simp only [invalid,false_and,Bool.false_eq_true]

private theorem AssertionR1CS.readInput_generated {c : FormalAssertion F I} (system : AssertionR1CS c)
    (value : I F) {x : Nat} (inside : x ≤ ProvableType.size I) (out : Array F)
    (kept : ∀ i : Fin (ProvableType.size I), out[i.val+1]? = some (toElements value)[i.val]) :
    system.readInput (assertionPrefix value inside)
      (fun i : Fin (out.size - (x+1)) => out[x+i.val+1]?.getD 0) = value := by
  let values := fun k : Nat => out[k+1]?.getD 0
  have publicEq : assertionPrefix value inside = fun i : Fin x => values i.val := by
    funext i
    simp only [values,assertionPrefix,kept ⟨i.val,by omega⟩,Option.getD_some]
  rw [publicEq]
  apply (ProvableType.ext_iff ..).mpr
  intro i hi
  simp only [readInput,ProvableType.Clean.eval_varFromOffset,ProvableType.toElements_fromElements,
    Vector.getElem_mapRange,Nat.zero_add]
  let w := out.size - (x+1)
  unfold sourceEnvironment
  rw [envOfWitness_get_of_signalOfVar (system.input_signal i hi)]
  change readSignal (R1CS.𝕫 (sz := size system.rows.length x w) (statement (fun i : Fin x => values i.val))
    (fun i : Fin w => values (x+i.val))) (i + 1) = _
  have cell := kept ⟨i,hi⟩
  have inOut := (Array.getElem?_eq_some_iff.mp cell).1
  change i+1 < out.size at inOut
  have bound : i+1 < (size system.rows.length x w).n := by simp only [size,w]; omega
  rw [readSignal,dite_eq_left bound,assignment_at values]
  simpa only [Fin.val_mk,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,values,Option.getD_some] using congrArg (fun opt => opt.getD 0) cell

/-- A client may require another relation on the same private input as the Clean assertion.
The right side reads those fields from the accepting ArkLib assignment at the chosen
public cut. This preserves the witness when composing a circuit with a residual verifier. -/
theorem AssertionR1CS.language_with_iff {c : FormalAssertion F I} (system : AssertionR1CS c)
    {x : Nat} (pub : Fin x → F) (inside : x ≤ ProvableType.size I) (residual : I F → Prop)
    (admissible : ∀ value, assertionPrefix value inside = pub → residual value → c.Assumptions value) :
    (∃ value, assertionPrefix value inside = pub ∧ residual value ∧ c.Spec value) ↔
      ∃ wit : Fin (system.signals - (x+1)) → F, residual (system.readInput pub wit) ∧ check system.rows pub wit = true := by
  constructor
  · rintro ⟨value,publicEq,other,spec⟩
    obtain ⟨out,_,count,cells,checked⟩ := system.check_of_spec_cells value x inside (admissible value publicEq other) spec
    subst pub
    rw [← count]
    exact ⟨_,(system.readInput_generated value inside out cells).symm ▸ other,checked⟩
  · rintro ⟨wit,other,checked⟩
    have publicEq := system.eval_prefix inside pub wit
    have yields := assertion_of_check c (varFromOffset I 0) _ system.flatOps system.compiled pub wit checked
    exact ⟨_,publicEq,other,yields (admissible _ publicEq other)⟩

/-- With all typed fields private, an accepting matrix witness opens the original input
for any client relation on those same fields. The public statement fixes the circuit. -/
theorem AssertionR1CS.private_language_with_iff {c : FormalAssertion F I} (system : AssertionR1CS c)
    (residual : I F → Prop) (admissible : ∀ value, residual value → c.Assumptions value) :
    let pub := fun _ : Fin 0 => (0 : F)
    (∃ value, residual value ∧ c.Spec value) ↔ ∃ wit : Fin (system.signals - 1) → F,
      residual (system.readInput pub wit) ∧ check system.rows pub wit = true := by
  intro pub
  have same := system.language_with_iff pub (Nat.zero_le _) residual (fun value _ => admissible value)
  have emptyCut (value : I F) : assertionPrefix value (Nat.zero_le _) = pub := funext fun i => i.elim0
  simpa only [emptyCut,true_and] using same

/-- At a verifier-selected public prefix, ArkLib's private completions recognize exactly
the typed inputs with that prefix satisfying the Clean specification. The source assumptions
must hold on this public domain, as required by the assertion's soundness contract. -/
theorem AssertionR1CS.language_iff {c : FormalAssertion F I} (system : AssertionR1CS c)
    {x : Nat} (pub : Fin x → F) (inside : x ≤ ProvableType.size I)
    (admissible : ∀ value, assertionPrefix value inside = pub → c.Assumptions value) :
    (∃ value, assertionPrefix value inside = pub ∧ c.Spec value) ↔
      ∃ wit : Fin (system.signals - (x + 1)) → F, check system.rows pub wit = true := by
  simpa only [true_and] using system.language_with_iff pub inside (fun _ => True) (fun value pre _ => admissible value pre)

/-- For a fully public typed input the semantic assertion is equivalent to the
existence of an ArkLib private witness of the compiler's declared size. -/
theorem AssertionR1CS.spec_iff {c : FormalAssertion F I} (system : AssertionR1CS c) (value : I F)
    (assumptions : c.Assumptions value) :
    c.Spec value ↔ ∃ wit : Fin (system.signals - (ProvableType.size I + 1)) → F,
      check system.rows (fun i : Fin (ProvableType.size I) => (toElements value)[i.val]) wit = true := by
  let n := ProvableType.size I
  have same (v : I F) : assertionPrefix v (Nat.le_refl n) = (fun i : Fin n => (toElements value)[i.val]) ↔ v = value := by
    constructor
    · intro h
      exact (ProvableType.ext_iff v value).mpr (fun i hi => congrFun h ⟨i, hi⟩)
    · rintro rfl
      rfl
  rw [← system.language_iff _ le_rfl
    (fun v h => (same v).mp h ▸ assumptions)]
  simp [same]

end CleanArkLib
