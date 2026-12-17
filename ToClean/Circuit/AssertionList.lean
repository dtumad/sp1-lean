module

public import Clean.Circuit.Subcircuit
public import Clean.Utils.Tactics.CircuitProofStart

/-! # Conjunction of bundled Clean assertions

A verifier may install a finite registry of assertions with different witness
lengths. The combined assertion preserves each child's semantic assumptions,
specification, channel requirements and local witness computation.
-/

@[expose] public section

open Clean

namespace Clean.FormalAssertion
open Circuit

variable {F : Type} [FiniteField F] {I : TypeMap} [ProvableType I]

/-- Pull an assertion back along a wiring function. Evaluation must give the stated
map of values, so all assumptions, guarantees and witness computations use the same input. -/
def contramap {J : TypeMap} [ProvableType J] (a : FormalAssertion F I)
    (wires : Var J F → Var I F) (values : J F → I F)
    (agrees : ∀ (env : Environment F) (v : Var J F), eval env (wires v) = values (eval env v)) :
    FormalAssertion F J where
  main v := assertion a (wires v)
  channelsWithRequirements := a.channelsWithRequirements
  computableWitnesses := by
    simp only [circuit_norm]
    intro n v env env'
    refine ⟨?_, fun _ _ => rfl⟩
    intro same
    apply FormalAssertion.toSubcircuit_computableWitnesses _ rfl
    intro _
    rw [agrees, agrees, same]
  Assumptions v := a.Assumptions (values v)
  Spec v := a.Spec (values v)
  soundness := by
    circuit_proof_start
    subst input
    rw [agrees] at h_holds ⊢
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start
    subst input
    rw [agrees]
    exact ⟨h_assumptions,h_spec⟩

/-- Check both assertions on the same input. -/
def conjunction (a b : FormalAssertion F I) : FormalAssertion F I where
  main input := do
    assertion a input
    assertion b input
  channelsWithRequirements := a.channelsWithRequirements ++ b.channelsWithRequirements
  Assumptions input := a.Assumptions input ∧ b.Assumptions input
  Spec input := a.Spec input ∧ b.Spec input
  soundness := by
    circuit_proof_start
    subst input
    exact ⟨⟨h_holds.1 h_assumptions.1, h_holds.2 h_assumptions.2⟩, Or.inr h_assumptions.1, Or.inr h_assumptions.2⟩
  completeness := by
    circuit_proof_start
    subst input
    exact ⟨⟨h_assumptions.1, h_spec.1⟩, h_assumptions.2, h_spec.2⟩

/-- Check two assertions in sequence when success of the first supplies the assumptions
of the second. Both read the same input and retain their original channel requirements. -/
def andThen (a b : FormalAssertion F I) (supplies : ∀ x, a.Spec x → b.Assumptions x) :
    FormalAssertion F I where
  main input := do
    assertion a input
    assertion b input
  channelsWithRequirements := a.channelsWithRequirements ++ b.channelsWithRequirements
  computableWitnesses := (a.conjunction b).computableWitnesses
  Assumptions := a.Assumptions
  Spec input := a.Spec input ∧ b.Spec input
  soundness := by
    circuit_proof_start
    subst input
    have first := h_holds.1 h_assumptions
    have ready := supplies _ first
    exact ⟨⟨first,h_holds.2 ready⟩,Or.inr h_assumptions,Or.inr ready⟩
  completeness := by
    circuit_proof_start
    subst input
    exact ⟨⟨h_assumptions,h_spec.1⟩,supplies _ h_spec.1,h_spec.2⟩

/-- Run every assertion in order, including the empty conjunction. -/
def all : List (FormalAssertion F I) → FormalAssertion F I
  | [] => {
    main := fun _ => pure ()
    Spec := fun _ => True
    soundness := by circuit_proof_start
    completeness := by circuit_proof_start }
  | a :: rest => conjunction a (all rest)

theorem all_spec (as : List (FormalAssertion F I)) (input : I F) :
    (all as).Spec input ↔ ∀ a ∈ as, a.Spec input := by
  induction as <;> simp [all, conjunction, *]

theorem all_assumptions (as : List (FormalAssertion F I)) (input : I F) :
    (all as).Assumptions input ↔ ∀ a ∈ as, a.Assumptions input := by
  induction as <;> simp [all, conjunction, *]

variable {J : TypeMap} [ProvableType J]

/-- Check every vector entry against the same shared input, including an empty vector. -/
def forEachWith (a : FormalAssertion F (ProvablePair I J)) (n : Nat) :
    FormalAssertion F (ProvablePair I (ProvableVector J n)) :=
  all (List.ofFn fun i : Fin n =>
    a.contramap (J := ProvablePair I (ProvableVector J n))
      (fun x => (x.1,x.2[i.val])) (fun x => (x.1,x.2[i.val])) (fun env x => by
        simp only [circuit_norm, getElem_eval_vector (α := J)]))

theorem forEachWith_spec (a : FormalAssertion F (ProvablePair I J)) (n : Nat)
    (x : ProvablePair I (ProvableVector J n) F) :
    (forEachWith a n).Spec x ↔ ∀ i : Fin n, a.Spec (x.1,x.2[i.val]) := by
  simp only [forEachWith, all_spec, List.forall_mem_ofFn_iff, contramap]

theorem forEachWith_assumptions (a : FormalAssertion F (ProvablePair I J)) (n : Nat)
    (x : ProvablePair I (ProvableVector J n) F) :
    (forEachWith a n).Assumptions x ↔ ∀ i : Fin n, a.Assumptions (x.1,x.2[i.val]) := by
  simp only [forEachWith, all_assumptions, List.forall_mem_ofFn_iff, contramap]

section Registry
open ProvableStruct
variable {α : Type} (J : α → WithProvableType)

/-- Heterogeneous private inputs, in registry order. A verifier-owned registry
determines their shape. The shared input occurs once, outside this product. -/
def registryInputs : List α → WithProvableType
  | [] => ⟨fields 0, inferInstance⟩
  | i :: is => ⟨ProvablePair (J i).type (registryInputs is).type, inferInstance⟩

variable (check : (i : α) → FormalAssertion F (ProvablePair I (J i).type))

/-- Pair two private inputs while sharing the public or previously bound value. -/
def pairWith {A B : TypeMap} [ProvableType A] [ProvableType B]
    (a : FormalAssertion F (ProvablePair I A)) (b : FormalAssertion F (ProvablePair I B)) :
    FormalAssertion F (ProvablePair I (ProvablePair A B)) :=
  conjunction
    (a.contramap (fun v => (v.1, v.2.1)) (fun x => (x.1, x.2.1)) (fun _ _ => by simp only [circuit_norm]))
    (b.contramap (fun v => (v.1, v.2.2)) (fun x => (x.1, x.2.2)) (fun _ _ => by simp only [circuit_norm]))

/-- Install assertions with one shared input and one private input per entry. -/
def registry : (is : List α) → FormalAssertion F (ProvablePair I (registryInputs J is).type)
  | [] => all []
  | i :: rest => pairWith (check i) (registry rest)

/-- The packed registry admits an opening exactly when each installed assertion
admits its own opening at the same shared value. -/
theorem registry_exists_iff (is : List α) (x : I F) :
    (∃ t, (registry J check is).Spec (x, t)) ↔ ∀ i ∈ is, ∃ t, (check i).Spec (x, t) := by
  induction is with
  | nil => exact ⟨fun _ _ => nofun, fun _ => ⟨#v[], trivial⟩⟩
  | cons i rest ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨⟨t, ts⟩, ht, hs⟩
      exact ⟨⟨t, ht⟩, ⟨ts, hs⟩⟩
    · rintro ⟨⟨t, ht⟩, ⟨ts, hs⟩⟩
      exact ⟨(t, ts), ht, hs⟩

/-- Pack a family of generated private inputs in the same order as the circuit. -/
def registryInputs.ofFn (value : (i : α) → (J i).type F) : (is : List α) → (registryInputs J is).type F
  | [] => #v[]
  | i :: rest => (value i, registryInputs.ofFn value rest)

theorem registry_ofFn_spec (value : (i : α) → (J i).type F) (is : List α) (x : I F) :
    (registry J check is).Spec (x, registryInputs.ofFn J value is) ↔ ∀ i ∈ is, (check i).Spec (x, value i) := by
  induction is with
  | nil => simp [registry, all, registryInputs.ofFn]
  | cons i rest ih =>
    rw [List.forall_mem_cons]
    exact and_congr Iff.rfl ih

end Registry

/-- A verifier-known impossible statement represented by a single inconsistent equation. -/
def reject : FormalAssertion F I where
  main _ := assertZero 1
  Spec _ := False
  soundness := by circuit_proof_start
  completeness := by circuit_proof_start

end Clean.FormalAssertion
