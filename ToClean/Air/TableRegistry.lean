module

public import ToClean.Air.TableSlots
public import ToClean.Circuit.AssertionList

/-! # A finite registry of bounded AIR row assertions

Each entry retains its own component width, equations and verifier-chosen height.
The registry takes only the concatenated private blocks. Packing a lookup-free family
of native tables into it checks exactly the local equations on those tables.
-/

@[expose] public section

namespace Air.Flat.TableRegistry
open Circuit ProvableStruct
variable {F α : Type} [FiniteField F] (component : α → Component F) (capacity : α → Nat)

/-- A physical row block with the width and height of its registered component. -/
abbrev block (i : α) : WithProvableType := ⟨TableSlots.Input (component i).width (capacity i),inferInstance⟩

/-- One private block per registry entry, in order. -/
abbrev Input (ids : List α) := (FormalAssertion.registryInputs (block component capacity) ids).type

/-- Wire one component to its private block in the shared registry. -/
def check (i : α) : FormalAssertion F (ProvablePair (fields 0) (block component capacity i).type) :=
  (TableSlots.block (component i).width (capacity i) (component i).operations.constraints).contramap
    Prod.snd Prod.snd (fun _ _ => by simp only [circuit_norm])

/-- Verify only the local rows of these components on one heterogeneous assignment. -/
def circuit (ids : List α) : FormalAssertion F (Input component capacity ids) :=
  (FormalAssertion.registry (block component capacity) (check component capacity) ids).contramap (J := Input component capacity ids)
    (fun x => ((#v[] : Vector (Expression F) 0),x)) (fun x => ((#v[] : Vector F 0),x)) (fun _ _ => by simp only [circuit_norm])

/-- The registry imposes no preconditions on the prover's fields. -/
theorem assumptions (ids : List α) (x : Input component capacity ids F) : (circuit component capacity ids).Assumptions x := by
  induction ids with
  | nil => trivial
  | cons i rest ih => exact ⟨trivial,ih x.2⟩

/-- Pack the submitted cells in the same order as the heterogeneous verifier. -/
def pack (ids : List α) (cells : α → List (Array F)) : Input component capacity ids F :=
  FormalAssertion.registryInputs.ofFn (block component capacity)
    (fun i => TableSlots.packCells (component i).width (capacity i) (cells i)) ids

/-- Each native table that fits contributes its entire local constraint predicate,
including padding. Every occurrence in the registry is checked. -/
theorem pack_iff (ids : List α) (tables : α → Table F)
    (installed : ∀ i ∈ ids, (tables i).component = component i)
    (room : ∀ i ∈ ids, (tables i).length ≤ capacity i)
    (free : ∀ i ∈ ids, (tables i).component.operations.lookups = []) :
    (circuit component capacity ids).Spec (pack component capacity ids fun i => (tables i).table) ↔
      ∀ i ∈ ids, (tables i).Constraints := by
  refine (FormalAssertion.registry_ofFn_spec (block component capacity) (check component capacity)
    (fun i => TableSlots.packCells (component i).width (capacity i) (tables i).table) ids #v[]).trans ?_
  apply forall_congr'
  intro i
  apply forall_congr'
  intro member
  have placed := installed i member
  exact TableSlots.packCells_iff (tables i) _ _ _ (congrArg Component.width placed) (room i member)
    (congrArg (fun c : Component F => c.operations.constraints) placed) (free i member)

end Air.Flat.TableRegistry
