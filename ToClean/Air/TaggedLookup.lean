module

public import ToClean.Air.FiniteMembership
public import ToClean.Circuit.AssertionList

/-! # Finite lookups with privately computed eligible rows

Each candidate supplies a typed payload and an eligibility field. The query must
match an entire candidate with tag one. The same candidate expressions can
authenticate a batch of publications on their nonzero field multiplicities.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.FiniteLookup
open Circuit

variable {F : Type} [FiniteField F] {C Row : TypeMap} [ProvableType C] [ProvableType Row] {n : Nat}

/-- Typed candidate expressions and their meanings on a shared private input. -/
structure TaggedRows (F : Type) [FiniteField F] (C Row : TypeMap) [ProvableType C] [ProvableType Row] (n : Nat) where
  /-- Expressions for the full payload and its eligibility field at each slot. -/
  wires : Var C F → Fin n → Var (ProvablePair Row field) F
  /-- Field values denoted by an evaluated candidate. -/
  values : C F → Fin n → ProvablePair Row field F
  eval_wires (env : Environment F) (v : Var C F) (i : Fin n) :
    eval env (wires v i) = values (eval env v) i

namespace TaggedRows
variable (rows : TaggedRows F C Row n)
/-- A typed payload followed by its eligibility or multiplicity cell. -/
abbrev Tagged (Row : TypeMap) := ProvablePair Row field

/-- Serialize the query with tag one and every candidate with its own tag. -/
def input {R : Type} [One R] (row : C R → Fin n → Tagged Row R)
    (x : ProvablePair C Row R) : Input (size (Tagged Row)) n R :=
  (toElements (M := Tagged Row) (x.2,1), Vector.ofFn fun i => toElements (M := Tagged Row) (row x.1 i))

theorem eval_input (env : Environment F) (x : Var (ProvablePair C Row) F) :
    eval env (input rows.wires x) = input rows.values (eval env x) := by
  have serialized (v : Var (Tagged Row) F) :
      eval env (toElements (M := Tagged Row) v) = toElements (M := Tagged Row) (eval env v) :=
    (ProvableType.Clean.eval_fields ..).trans (ProvableType.Clean.map_eval_toElements (α := Tagged Row) env v)
  simp only [circuit_norm]
  apply Prod.ext
  · simp only [input, serialized, circuit_norm]
  · apply Vector.ext
    intro i hi
    rw [← getElem_eval_vector (α := fields (size (Tagged Row)))]
    simp only [input, Vector.getElem_ofFn, serialized, rows.eval_wires, circuit_norm]

/-- Exact occurrence of an eligible payload. Several candidates may have the same value. -/
def Contains (ctx : C F) (r : Row F) := ∃ i, rows.values ctx i = (r,1)

private theorem input_spec (x : ProvablePair C Row F) :
    (circuit (size (Tagged Row)) n).Spec (input rows.values x) ↔ rows.Contains x.1 x.2 := by
  change toElements (M := Tagged Row) (x.2,1) ∈ (Vector.ofFn _).toList ↔ _
  simp only [Vector.toList_ofFn, List.mem_ofFn, ProvableType.toElements_inj_iff, Contains]

/-- A single required lookup into the shared private rows. -/
def lookup : FormalAssertion F (ProvablePair C Row) :=
  (circuit (size (Tagged Row)) n).contramap (input rows.wires) (input rows.values) rows.eval_input

theorem lookup_spec (x : ProvablePair C Row F) : rows.lookup.Spec x ↔ rows.Contains x.1 x.2 :=
  rows.input_spec x

/-- One publication may use an arbitrary field weight. Zero weight requires no matching row. -/
def weightedPort : FormalAssertion F (ProvablePair C (Tagged Row)) :=
  (weighted (size (Tagged Row)) n).contramap (J := ProvablePair C (Tagged Row))
    (fun x => (input rows.wires (x.1,x.2.1),x.2.2))
    (fun x => (input rows.values (x.1,x.2.1),x.2.2)) (fun env x => by
      have agrees := rows.eval_input env (x.1,x.2.1)
      simpa only [circuit_norm] using congrArg (fun a => (a, eval env x.2.2)) agrees)

/-- Authenticate all publications against the same private candidates. -/
def publications (count : Nat) :
    FormalAssertion F (ProvablePair C (ProvableVector (ProvablePair Row field) count)) :=
  rows.weightedPort.forEachWith count

theorem publications_spec {count : Nat} (x : ProvablePair C (ProvableVector (ProvablePair Row field) count) F) :
    (rows.publications count).Spec x ↔ ∀ e ∈ x.2.toList, e.2 ≠ 0 → rows.Contains x.1 e.1 := by
  rw [publications, FormalAssertion.forEachWith_spec]
  simp only [List.forall_mem_iff_getElem,Vector.length_toList,Vector.getElem_toList]
  constructor
  · intro checked i hi paid
    exact (rows.input_spec (x.1,x.2[i].1)).mp ((checked ⟨i,hi⟩).resolve_left paid)
  · intro checked i
    by_cases paid : x.2[i.val].2 = 0
    · exact Or.inl paid
    · exact Or.inr ((rows.input_spec _).mpr (checked i.val i.isLt paid))

theorem publications_assumptions {count : Nat} (x : ProvablePair C (ProvableVector (ProvablePair Row field) count) F) :
    (rows.publications count).Assumptions x :=
  (FormalAssertion.forEachWith_assumptions ..).mpr (fun _ => trivial)

/-- Decide an entire batch by searching its fixed candidate slots for each funded message. -/
def decidePublications [DecidableEq (Row F)] {count : Nat}
    (x : ProvablePair C (ProvableVector (ProvablePair Row field) count) F) :
    Decidable ((rows.publications count).Spec x) := by
  letI (r : Row F) : Decidable (rows.Contains x.1 r) := by unfold Contains; infer_instance
  exact decidable_of_iff _ (rows.publications_spec x).symm

end TaggedRows
end Clean.Air.Flat.FiniteLookup
