module

public import SP1ToMathlib.MultisetWalk
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Ranked balance gives an exhaustive trail

Plain interaction balance produces only a subtrail; disconnected balanced cycles may remain.  VM
soundness needs a stronger statement: every real transition row occurs exactly once in the semantic
execution order.  The missing ingredient is a well-founded rank, instantiated by the decoded State
clock.  If every edge strictly raises that rank, no nonempty balanced residue can exist.

This file isolates that generic graph fact from SP1's field encodings, row decoder, and Sail semantics.
The production grounding engine must prove the two premises from the actual witness:

1. endpoint-multiset balance, supplied directly by the typed interaction-bus bridge; and
2. strict rank increase for every decoded real row, from its schedule constraints.

It then receives an exhaustive ordered trace.  Operand currency and the per-chip step theorem are a
separate induction over that trace. -/

@[expose] public section

namespace Multiset.RankedGrounding

open Multiset.Walk

universe u v

variable {Edge : Type u} {Vertex : Type v}

/-- For a list of transitions, endpoint balance relates the targets with the initial
vertex to the sources with the final vertex. Both lists retain every occurrence. -/
theorem endpointBalanced_coe_iff (rows : List Edge) (edge : Edge → Vertex × Vertex)
    (initial final : Vertex) :
    EndpointBalanced (↑rows) edge initial final ↔
      (initial :: rows.map (fun row => (edge row).2)).Perm
        (final :: rows.map (fun row => (edge row).1)) := by
  simp only [EndpointBalanced, Multiset.map_coe, Multiset.cons_coe, Multiset.coe_eq_coe]

/-- Every walk has the expected telescoping endpoint-multiset balance. -/
theorem endpointBalanced_of_isWalk (edge : Edge → Vertex × Vertex) :
    ∀ {initial final : Vertex} {path : List Edge}, IsWalk edge initial final path →
      EndpointBalanced (↑path) edge initial final
  | initial, final, [], walk => by
      simp only [IsWalk] at walk
      simp [EndpointBalanced, walk]
  | initial, final, row :: rest, walk => by
      obtain ⟨source, tail⟩ := walk
      have ih := endpointBalanced_of_isWalk edge tail
      change (edge row).2 ::ₘ (↑rest : Multiset Edge).map (fun row => (edge row).2) =
        final ::ₘ (↑rest : Multiset Edge).map (fun row => (edge row).1) at ih
      change initial ::ₘ (edge row).2 ::ₘ (↑rest : Multiset Edge).map (fun row => (edge row).2) =
        final ::ₘ (edge row).1 ::ₘ (↑rest : Multiset Edge).map (fun row => (edge row).1)
      rw [← source, Multiset.cons_swap final (edge row).1]
      exact congrArg (Multiset.cons (edge row).1) ih

/-- A finite collection of strictly increasing edges cannot be closed. This statement
also works for an empty vertex type, with no distinguished endpoint. -/
theorem eq_zero_of_closed (edges : Multiset Edge)
    (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ)
    (endpointEq : edges.map (fun row => (edge row).2) = edges.map (fun row => (edge row).1))
    (increases : ∀ row ∈ edges, rank (edge row).1 < rank (edge row).2) :
    edges = 0 := by
  by_contra nonempty
  obtain ⟨row, member⟩ := Multiset.exists_mem_of_ne_zero nonempty
  have sumLt :
      (edges.map fun row => rank (edge row).1).sum <
        (edges.map fun row => rank (edge row).2).sum :=
    Multiset.sum_lt_sum
      (fun row member => (increases row member).le)
      ⟨row, member, increases row member⟩
  have sumEq :
      (edges.map fun row => rank (edge row).2).sum =
        (edges.map fun row => rank (edge row).1).sum := by
    have mapped := congrArg (fun rows : Multiset Vertex => (rows.map rank).sum) endpointEq
    simpa only [Multiset.map_map, Function.comp_apply] using mapped
  exact (ne_of_lt sumLt) sumEq.symm

/-- List form with the two endpoint lists equal up to permutation. -/
theorem nil_of_strict_balance (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ)
    (rows : List Edge)
    (closed : (rows.map (fun row => (edge row).2)).Perm (rows.map (fun row => (edge row).1)))
    (strict : ∀ row ∈ rows, rank (edge row).1 < rank (edge row).2) : rows = [] := by
  have empty := eq_zero_of_closed (↑rows) edge rank
    (by simpa only [Multiset.map_coe, Multiset.coe_eq_coe] using closed) strict
  simpa using empty

/-- Cancelling a common boundary reduces a cycle to a closed multiset. -/
theorem eq_zero_of_endpointBalanced_self (edges : Multiset Edge)
    (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ) {initial : Vertex}
    (increases : ∀ row ∈ edges, rank (edge row).1 < rank (edge row).2)
    (balanced : EndpointBalanced edges edge initial initial) :
    edges = 0 :=
  eq_zero_of_closed edges edge rank ((Multiset.cons_inj_right initial).mp balanced) increases

/-- A trail that uses every edge exactly once.  Equality as a multiset permits the path order to be
derived rather than assumed while retaining duplicate row labels faithfully. -/
def ExhaustiveTrail (edges : Multiset Edge) (edge : Edge → Vertex × Vertex)
    (initial final : Vertex) : Prop :=
  ∃ path : List Edge, IsWalk edge initial final path ∧ (↑path : Multiset Edge) = edges

/-- Strict progress exhausts the multiset because the unused edges are balanced. -/
theorem exists_exhaustiveTrail_of_endpointBalanced (edges : Multiset Edge)
    (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ) (initial final : Vertex)
    (balanced : EndpointBalanced edges edge initial final)
    (increases : ∀ row ∈ edges, rank (edge row).1 < rank (edge row).2) :
    ExhaustiveTrail edges edge initial final := by
  obtain ⟨path, walk, rest, rfl, residual⟩ := exists_trail edge edges initial final balanced
  have empty := eq_zero_of_endpointBalanced_self rest edge rank
    (fun row mem => increases row (Multiset.mem_add.mpr (.inr mem))) residual
  exact ⟨path, walk, by rw [empty, Multiset.add_zero]⟩

/-- If each row implements its own transition, the ranked order gives an execution
of exactly those rows. The embedding can keep a fixed frame around every vertex. -/
theorem exists_execution_of_endpointBalanced {σ : Type*} (rows : List Edge)
    (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ) (initial final : Vertex)
    (embed : Vertex → σ) (step : σ → Edge → Option σ)
    (balanced : EndpointBalanced (↑rows) edge initial final)
    (increases : ∀ row ∈ rows, rank (edge row).1 < rank (edge row).2)
    (executes : ∀ row ∈ rows, step (embed (edge row).1) row = some (embed (edge row).2)) :
    ∃ path : List Edge, path.Perm rows ∧ IsWalk edge initial final path ∧
      path.foldlM step (embed initial) = some (embed final) := by
  obtain ⟨path, walk, exhaustive⟩ :=
    exists_exhaustiveTrail_of_endpointBalanced (↑rows) edge rank initial final balanced increases
  have perm := Multiset.coe_eq_coe.mp exhaustive
  refine ⟨path, perm, walk, ?_⟩
  have valid := fun row (h : row ∈ path) => executes row (perm.mem_iff.mp h)
  clear perm exhaustive increases executes balanced
  induction path generalizing initial with
  | nil =>
    change initial = final at walk
    rw [walk]
    rfl
  | cons row rest ih =>
    obtain ⟨source, tail⟩ := walk
    rw [← source, List.foldlM_cons, valid row List.mem_cons_self]
    exact ih _ tail (fun other member => valid other (List.mem_cons_of_mem _ member))

private theorem chain (edge : Edge → Vertex × Vertex) {initial final : Vertex}
    {path : List Edge} (walk : IsWalk edge initial final path) :
    path.IsChain (fun a b => (edge a).2 = (edge b).1) := by
  induction path generalizing initial with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨_, tail⟩ := walk
    cases rest with
    | nil => exact .singleton _
    | cons b rest => exact List.isChain_cons_cons.mpr ⟨tail.1.symm, ih tail⟩

/-- Incoming ranks follow the order of the walk. -/
theorem sourceRanks_pairwise_of_isWalk (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ)
    {initial final : Vertex} {path : List Edge} (walk : IsWalk edge initial final path)
    (increases : ∀ row ∈ path, rank (edge row).1 < rank (edge row).2) :
    (path.map fun row => rank (edge row).1).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise, List.isChain_map]
  refine (chain edge walk).imp_of_mem_imp ?_
  intro a b ha _ eq
  simpa only [eq] using increases a ha

/-- Destination ranks follow the same order when the timestamp labels the successor. -/
theorem targetRanks_pairwise_of_isWalk (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ)
    {initial final : Vertex} {path : List Edge} (walk : IsWalk edge initial final path)
    (increases : ∀ row ∈ path, rank (edge row).1 < rank (edge row).2) :
    (path.map fun row => rank (edge row).2).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise, List.isChain_map]
  refine (chain edge walk).imp_of_mem_imp ?_
  intro a b _ hb eq
  simpa only [← eq] using increases b hb

/-- Strict clock progress makes every event's incoming rank distinct, including duplicate
physical occurrences. No assumption about the initial rank or a terminal instruction is needed. -/
theorem sourceRanks_nodup_of_isWalk (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ)
    {initial final : Vertex} {path : List Edge} (walk : IsWalk edge initial final path)
    (increases : ∀ row ∈ path, rank (edge row).1 < rank (edge row).2) :
    (path.map fun row => rank (edge row).1).Nodup :=
  (sourceRanks_pairwise_of_isWalk edge rank walk increases).imp ne_of_lt

/-- Balance and a strict local rank force destination uniqueness. This is the boundary-provider
payoff: assigning each address to the target of an ordered control edge rules out duplicate
initial/final records, including identical duplicate rows in the witness multiset. -/
theorem targets_nodup_of_endpointBalanced (edges : Multiset Edge)
    (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ) (initial final : Vertex)
    (balanced : EndpointBalanced edges edge initial final)
    (increases : ∀ row ∈ edges, rank (edge row).1 < rank (edge row).2) :
    (edges.map fun row => (edge row).2).Nodup := by
  obtain ⟨path, walk, exhaustive⟩ :=
    exists_exhaustiveTrail_of_endpointBalanced edges edge rank initial final balanced increases
  rw [← exhaustive, Multiset.map_coe, Multiset.coe_nodup]
  apply List.Nodup.of_map rank
  have sorted := targetRanks_pairwise_of_isWalk edge rank walk (fun row member =>
    increases row (exhaustive ▸ Multiset.mem_coe.mpr member))
  rw [List.map_map]
  exact sorted.imp ne_of_lt

/-- Endpoint balance survives any projection of the structural channel key. -/
theorem EndpointBalanced.map {Other : Type*} (edges : Multiset Edge)
    (edge : Edge → Vertex × Vertex) (initial final : Vertex)
    (balanced : EndpointBalanced edges edge initial final) (project : Vertex → Other) :
    EndpointBalanced edges (fun row => (project (edge row).1, project (edge row).2))
      (project initial) (project final) := by
  simpa only [EndpointBalanced, Multiset.map_cons, Multiset.map_map, Function.comp_apply] using
    congrArg (Multiset.map project) balanced

/-- Keys tied to a destination rank inherit uniqueness, without requiring an injective encoding
or a caller-supplied uniqueness premise. -/
theorem keys_nodup_of_endpointBalanced {Key : Type*} (edges : Multiset Edge)
    (edge : Edge → Vertex × Vertex) (rank : Vertex → ℕ) (key : Edge → Key) (encode : Key → ℕ)
    (initial final : Vertex) (balanced : EndpointBalanced edges edge initial final)
    (increases : ∀ row ∈ edges, rank (edge row).1 < rank (edge row).2)
    (keyEq : ∀ row ∈ edges, rank (edge row).2 = encode (key row)) :
    (edges.map key).Nodup := by
  have projected := balanced.map edges edge initial final rank
  have unique := targets_nodup_of_endpointBalanced edges _ id _ _ projected increases
  have mapped : edges.map (fun row => rank (edge row).2) = (edges.map key).map encode := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    exact keyEq
  rw [mapped] at unique
  exact Multiset.Nodup.of_map _ unique

/-- List form of distinct destination ranks. The list-to-multiset transport is checked over
opaque rows, so applications to decoded physical AIR tables do not unfold their decoders. -/
theorem rankedKeys_nodup_list (rows : List Edge) (edge : Edge → Vertex × Vertex)
    (rank : Vertex → ℕ) (initial final : Vertex)
    (balanced : EndpointBalanced (↑rows : Multiset Edge) edge initial final)
    (strict : ∀ row ∈ rows, rank (edge row).1 < rank (edge row).2) :
    (rows.map fun row => rank (edge row).2).Nodup := by
  exact keys_nodup_of_endpointBalanced _ edge rank
    (fun row => rank (edge row).2) id initial final balanced strict (fun _ _ => rfl)

end Multiset.RankedGrounding
