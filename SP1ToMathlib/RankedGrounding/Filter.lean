module

public import SP1ToMathlib.RankedGrounding

import Mathlib.Algebra.Order.Group.Multiset

/-! # Filtering balanced endpoints

A projection can turn a class of edges into loops, which cancel exactly. For the
remaining edges, a predicate on vertices propagates from the boundary when
each edge preserves the predicate or establishes it at its target, and edges
between bad vertices strictly increase a rank. The filter first excludes bad
sources of establishing edges by cardinality, then rules out a closed residue
of bad preserving edges by strict progress. -/

public section

namespace Multiset.RankedGrounding

universe u v

variable {Edge : Type u} {Vertex : Type v}

/-- **Self-loop cancellation.** Edges whose two endpoints coincide contribute the same multiset to
the produced and consumed sides, so they cancel from the endpoint balance. -/
theorem endpointBalanced_of_cancel_loops (edges loops : Multiset Edge) (edge : Edge → Vertex × Vertex) (initial final : Vertex)
    (hloops : ∀ l ∈ loops, (edge l).1 = (edge l).2)
    (balanced : EndpointBalanced (edges + loops) edge initial final) :
    EndpointBalanced edges edge initial final := by
  unfold EndpointBalanced at balanced ⊢
  rw [Multiset.map_add, Multiset.map_add,
    Multiset.map_congr (rfl : loops = loops) (fun l hl => (hloops l hl).symm)] at balanced
  have shifted :
      (initial ::ₘ edges.map fun row => (edge row).2) + loops.map (fun row => (edge row).1) =
        (final ::ₘ edges.map fun row => (edge row).1) + loops.map (fun row => (edge row).1) := by
    simpa only [Multiset.cons_add] using balanced
  exact add_right_cancel shifted

/-- Balance over mapped labels pulls back along the label map. -/
theorem endpointBalanced_of_map {Edge' : Type*} (g : Edge' → Edge)
    (edges : Multiset Edge') (edge : Edge → Vertex × Vertex) (initial final : Vertex)
    (balanced : EndpointBalanced (edges.map g) edge initial final) :
    EndpointBalanced edges (fun e => edge (g e)) initial final := by
  unfold EndpointBalanced at balanced ⊢
  simpa only [Multiset.map_map, Function.comp_def] using balanced

section Filter

variable (edge : Edge → Vertex × Vertex) (Good : Vertex → Prop) (rank : Vertex → ℕ)

/-- **The goodness filter.** In an endpoint-balanced multiset `presEdges + consEdges` over a good
boundary, where every `presEdges` member preserves goodness across its endpoints and strictly
raises `rank` whenever its endpoints are bad, and every `consEdges` member has a good target,
every endpoint of every edge is good. -/
theorem good_of_endpointBalanced
    (presEdges consEdges : Multiset Edge) (initial final : Vertex)
    (balanced : EndpointBalanced (presEdges + consEdges) edge initial final)
    (hinit : Good initial) (hfinal : Good final)
    (hpres : ∀ e ∈ presEdges, (Good (edge e).1 ↔ Good (edge e).2) ∧
      (¬ Good (edge e).1 → rank (edge e).1 < rank (edge e).2))
    (hcons : ∀ e ∈ consEdges, Good (edge e).2) :
    (∀ e ∈ presEdges, Good (edge e).1 ∧ Good (edge e).2) ∧
      ∀ e ∈ consEdges, Good (edge e).1 := by
  classical
  -- Filter the endpoint-multiset equality down to the bad vertices; the good boundary drops out.
  have filtered := congrArg (Multiset.filter fun v => ¬ Good v) balanced
  rw [Multiset.filter_cons_of_neg (p := fun v => ¬ Good v) _ (not_not_intro hinit),
    Multiset.filter_cons_of_neg (p := fun v => ¬ Good v) _ (not_not_intro hfinal),
    Multiset.map_add, Multiset.map_add,
    Multiset.filter_add, Multiset.filter_add, Multiset.filter_map, Multiset.filter_map,
    Multiset.filter_map, Multiset.filter_map] at filtered
  -- The consumer targets are all good, so their bad-target filter is empty.
  rw [show consEdges.filter ((fun v => ¬ Good v) ∘ fun row => (edge row).2) = 0 from
    Multiset.filter_eq_nil.mpr fun e he => not_not_intro (hcons e he)] at filtered
  -- Preserving edges have bad targets exactly when they have bad sources.
  rw [show presEdges.filter ((fun v => ¬ Good v) ∘ fun row => (edge row).2)
      = presEdges.filter ((fun v => ¬ Good v) ∘ fun row => (edge row).1) from
    Multiset.filter_congr fun e he => not_congr (hpres e he).1.symm] at filtered
  set badPres := presEdges.filter ((fun v => ¬ Good v) ∘ fun row => (edge row).1) with hbadPres
  set badCons := consEdges.filter ((fun v => ¬ Good v) ∘ fun row => (edge row).1) with hbadCons
  simp only [Multiset.map_zero, add_zero] at filtered
  -- Cardinality: the bad consumer pulls are surplus, so there are none.
  have cardEq := congrArg Multiset.card filtered
  rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, Multiset.card_map] at cardEq
  have badConsNil : badCons = 0 := by
    rw [← Multiset.card_eq_zero]
    omega
  rw [badConsNil, Multiset.map_zero, add_zero] at filtered
  have badPresNil : badPres = 0 := by
    refine eq_zero_of_closed badPres edge rank filtered ?_
    intro row member
    obtain ⟨inside, bad⟩ := Multiset.mem_filter.mp member
    exact (hpres row inside).2 bad
  -- Assemble: no bad sources anywhere, and targets inherit goodness.
  have presGood : ∀ e ∈ presEdges, Good (edge e).1 := by
    intro e he
    by_contra bad
    exact absurd (Multiset.mem_filter.mpr ⟨he, bad⟩) (by rw [← hbadPres, badPresNil]; simp)
  refine ⟨fun e he => ⟨presGood e he, (hpres e he).1.mp (presGood e he)⟩, fun e he => ?_⟩
  by_contra bad
  exact absurd (Multiset.mem_filter.mpr ⟨he, bad⟩) (by rw [← hbadCons, badConsNil]; simp)

end Filter

/-- Project the ledger to canonical endpoints. Edges that become loops cancel,
leaving a complete path through all the strictly advancing rows. -/
theorem trail_of_canonical_balance {α V : Type*} (rows : List α)
    (edge : α → V × V) (bumps : Multiset (V × V)) (initial final : V)
    (canon : V → V) (rank : V → ℕ)
    (balanced : EndpointBalanced ((↑(rows.map edge) : Multiset (V × V)) + bumps) id initial final)
    (loops : ∀ pair ∈ bumps, canon pair.1 = canon pair.2)
    (increase : ∀ row ∈ rows, rank (canon (edge row).1) < rank (canon (edge row).2)) :
    ∃ ordered, Multiset.Walk.IsWalk (fun row => (canon (edge row).1, canon (edge row).2))
      (canon initial) (canon final) ordered ∧ ordered.Perm rows := by
  classical
  have mapped := EndpointBalanced.map _ id _ _ balanced canon
  have residue := endpointBalanced_of_cancel_loops
    (↑(rows.map edge) : Multiset (V × V)) bumps
    (fun pair => (canon pair.1, canon pair.2)) (canon initial) (canon final) loops mapped
  have rowBalance := endpointBalanced_of_map edge (↑rows)
    (fun pair => (canon pair.1, canon pair.2)) _ _ (by
      rw [Multiset.map_coe]; exact residue)
  obtain ⟨ordered, walk, exhaustive⟩ := exists_exhaustiveTrail_of_endpointBalanced (↑rows)
    (fun row => (canon (edge row).1, canon (edge row).2)) rank _ _ rowBalance
    (fun row member => increase row (Multiset.mem_coe.mp member))
  exact ⟨ordered, walk, Multiset.coe_eq_coe.mp exhaustive⟩

end Multiset.RankedGrounding
