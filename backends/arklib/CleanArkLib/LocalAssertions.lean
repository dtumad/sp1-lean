module

public import CleanArkLib.Gates
public import ToClean.Circuit.AssertionList
public import ToClean.Circuit.EmptyChannelInterface
public import ToClean.Circuit.SubcircuitProjection

/-! # Locality under composition of Clean assertions

Subcircuits can receive different wires and start at different offsets.
Proving both inventories empty for every such placement lets us compose
the proofs without expanding the operation list of a large assertion.
-/

@[expose] public section

open Clean

namespace CleanArkLib.TableSystem.Gates
open Circuit

variable {F : Type} [FiniteField F] {I J : TypeMap} [ProvableType I] [ProvableType J]

/-- No fixed lookups or channel interactions at any placement. -/
def LocalAssertion (a : FormalAssertion F I) : Prop :=
  ∀ (x : Var I F) (offset : Nat), ((a.main x).operations offset).lookups = [] ∧
    ((a.main x).operations offset).interactions = []

namespace LocalAssertion

variable {a b : FormalAssertion F I}

/-- In particular the canonical input and local witness suffix suffice. -/
theorem toLocal (ha : LocalAssertion a) : Local a :=
  ha (varFromOffset I 0) (size I)

/-- An empty declared channel interface discharges the interaction obligation. -/
theorem of_channels (a : FormalAssertion F I) (empty : a.base.channels = [])
    (lookups : ∀ x n, ((a.main x).operations n).lookups = []) : LocalAssertion a :=
  fun x n => ⟨lookups x n, a.base.interactions_eq_nil_of_channels_eq_nil empty x n⟩

theorem contramap (ha : LocalAssertion a) (wires : Var J F → Var I F) (values : J F → I F)
    (agrees : ∀ (env : Environment F) (v : Var J F), eval env (wires v) = values (eval env v)) :
    LocalAssertion (a.contramap wires values agrees) := by
  intro x n
  obtain ⟨lookups, interactions⟩ := ha (wires x) n
  simp [FormalAssertion.contramap, circuit_norm, FormalAssertion.toSubcircuit_interactions,
    lookups, interactions]

theorem conjunction (ha : LocalAssertion a) (hb : LocalAssertion b) :
    LocalAssertion (a.conjunction b) := by
  intro x n
  have leftLookups (k : Nat) := (ha x k).1
  have leftInteractions (k : Nat) := (ha x k).2
  have rightLookups (k : Nat) := (hb x k).1
  have rightInteractions (k : Nat) := (hb x k).2
  simp [FormalAssertion.conjunction, circuit_norm, FormalAssertion.toSubcircuit_interactions,
    leftLookups, leftInteractions, rightLookups, rightInteractions]

/-- Install any finite family without evaluating its length. -/
theorem all (xs : List (FormalAssertion F I)) (ok : ∀ a ∈ xs, LocalAssertion a) :
    LocalAssertion (FormalAssertion.all xs) := by
  induction xs with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp ok
    exact first.conjunction (ih rest)

end LocalAssertion
end CleanArkLib.TableSystem.Gates
