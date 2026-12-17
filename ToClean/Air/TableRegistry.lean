module

public import ToClean.Air.CertifiedTables
public import ToClean.Air.TableSlot
public import ToClean.Air.TableSlots
public import ToClean.Circuit.AssertionList

/-! # A finite registry of bounded AIR row assertions

Each entry retains its own component width, equations and verifier-chosen height.
The registry takes only the concatenated private blocks. Packing a lookup-free family
of native tables into it checks exactly the local equations on those tables.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.TableRegistry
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

/-- Move the selected local predicates of a lookup-free registry into its arithmetic
assertion. The ensemble checks all other selected tables and the original channel ledgers. -/
theorem checkSelected_iff {P : TypeMap} [ProvableType P] [ComputableRingChar F] {ens : Ensemble F P}
    (d : EnsembleCheck ens) (w : EnsembleWitness ens) (ids : List α)
    (slot : (i : α) → TableSlot ens.tables (component i)) (rows channels : String → Bool)
    (selected : ∀ i ∈ ids, rows ((slot i).table w).component.circuit.name = true)
    (room : ∀ i ∈ ids, ((slot i).table w).length ≤ capacity i)
    (free : ∀ i ∈ ids, ((slot i).table w).component.operations.lookups = []) :
    d.checkSelected w rows channels = true ↔
      d.checkSelected w (EnsembleCheck.exceptTables rows (ids.map fun i => (slot i).table w)) channels = true ∧
        (circuit component capacity ids).Spec (pack component capacity ids fun i => ((slot i).table w).table) := by
  have split := d.checkSelected_splitTables w rows channels (ids.map fun i => (slot i).table w)
    (by intro t hit; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit; exact (slot i).table_mem w)
    (by intro t hit; obtain ⟨i,member,rfl⟩ := List.mem_map.mp hit; exact selected i member)
  simp only [List.forall_mem_map] at split
  exact split.trans (and_congr_right fun _ =>
    (pack_iff component capacity ids (fun i => (slot i).table w) (fun i _ => (slot i).table_component w) room free).symm)

end Clean.Air.Flat.TableRegistry
