module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.MapFold

/-! # Trails from balance of endpoint multisets

A row is a directed edge. The boundary adds a source to the produced endpoints and
a sink to the consumed endpoints. As long as they differ, balance gives an outgoing
edge at the source. Cancelling one occurrence gives the same problem at its target.
The resulting walk leaves a balanced remainder, which can include disjoint cycles.
-/

@[expose] public section

namespace Multiset

universe u v

variable {α : Type u} {V : Type v}

namespace RankedGrounding

/-- Balance as equality of produced and consumed endpoint multisets.  For transitions
`source → target`, the boundary contributes the initial source on the produced side and the final
target on the consumed side. -/
def EndpointBalanced (edges : Multiset α) (edge : α → V × V)
    (initial final : V) : Prop :=
  initial ::ₘ edges.map (fun row => (edge row).2) =
    final ::ₘ edges.map (fun row => (edge row).1)

end RankedGrounding

namespace Walk

open RankedGrounding

/-- A walk along `edge`s from `a` to `b`: the edge list's sources and targets chain up
(`src = e₀.1`, `e_i.2 = e_{i+1}.1`, last `.2 = snk`); the empty walk requires `a = b`. -/
def IsWalk (edge : α → V × V) : V → V → List α → Prop
  | a, b, [] => a = b
  | a, b, x :: rest => (edge x).1 = a ∧ IsWalk edge (edge x).2 b rest

/-- An invariant holds at the last vertex and at every source visited along the walk.
Membership suffices even if a label occurs more than once. -/
theorem IsWalk.invariant {edge : α → V × V} {initial final : V} {path : List α}
    (walk : IsWalk edge initial final path) (P : V → Prop) (start : P initial)
    (step : ∀ row ∈ path, P (edge row).1 → P (edge row).2) :
    P final ∧ ∀ row ∈ path, P (edge row).1 := by
  induction path generalizing initial with
  | nil => exact ⟨(show initial = final from walk) ▸ start, by simp⟩
  | cons row rest ih =>
    obtain ⟨source, tail⟩ := walk
    have here : P (edge row).1 := source ▸ start
    obtain ⟨last, others⟩ := ih tail (step row List.mem_cons_self here)
      (fun r h => step r (List.mem_cons_of_mem _ h))
    exact ⟨last, List.forall_mem_cons.mpr ⟨here, others⟩⟩

/-- A property preserved by each edge holds at the final vertex. -/
theorem IsWalk.preserves {edge : α → V × V} {initial final : V} {path : List α}
    (walk : IsWalk edge initial final path) (P : V → Prop) (start : P initial)
    (step : ∀ row ∈ path, P (edge row).1 → P (edge row).2) : P final :=
  (walk.invariant P start step).1

/-- Extract a path without progress or uniqueness assumptions. The decomposition
counts every occurrence of each label, including those in the unused cycles. -/
theorem exists_trail (edge : α → V × V) (E : Multiset α) :
    ∀ (src snk : V), EndpointBalanced E edge src snk →
      ∃ path : List α, IsWalk edge src snk path ∧
        ∃ rest, E = ↑path + rest ∧ EndpointBalanced rest edge snk snk := by
  induction E using Multiset.strongInductionOn with
  | _ E ih =>
    intro src snk h
    by_cases same : src = snk
    · subst src
      exact ⟨[], rfl, E, by simp, h⟩
    unfold EndpointBalanced at h
    have hit : src ∈ snk ::ₘ E.map (fun a => (edge a).1) := by
      rw [← h]
      exact mem_cons_self _ _
    obtain ⟨e, he, first⟩ := mem_map.mp ((mem_cons.mp hit).resolve_left same)
    obtain ⟨tail, rfl⟩ := exists_cons_of_mem he
    rw [map_cons, map_cons, first, cons_swap snk src, cons_inj_right] at h
    obtain ⟨path, walk, rest, decomp, balanced⟩ := ih tail (lt_cons_self tail e) (edge e).2 snk h
    exact ⟨e :: path, ⟨first, walk⟩, rest, by rw [← cons_coe, cons_add, ← decomp], balanced⟩

/-- A walk over a mapped edge list is a walk of the composed edge function (the sum-typed trail's
per-injection projection). -/
theorem isWalk_map {β : Type*} (edge : β → V × V) (f : α → β) :
    ∀ (l : List α) (a b : V), IsWalk edge a b (l.map f) ↔
      IsWalk (fun x => edge (f x)) a b l
  | [], _, _ => Iff.rfl
  | _ :: rest, a, b => by
      simp only [List.map_cons]
      exact and_congr Iff.rfl (isWalk_map edge f rest _ b)

/-- **Transporting a walk along a pointwise correspondence.** Two row lists in the same order whose
edges agree entry for entry describe the same walk. This is what a *projection* of the trail needs:
the projected list is not a `List.map` of the original — the two row types are related by a relation,
not a function — so `isWalk_map` does not apply. -/
theorem isWalk_forall₂ {β : Type*} (edge : α → V × V) (edge' : β → V × V)
    (R : α → β → Prop) (hR : ∀ {x y}, R x y → edge x = edge' y) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      ∀ {a b : V}, IsWalk edge a b l → IsWalk edge' a b l'
  | [], [], _, _, _, h => h
  | x :: rest, y :: rest', hf, a, b, h => by
      obtain ⟨hxy, hrest⟩ := List.forall₂_cons.mp hf
      obtain ⟨hhead, htail⟩ := h
      refine ⟨?_, ?_⟩
      · rw [← hR hxy]; exact hhead
      · rw [← hR hxy]; exact isWalk_forall₂ edge edge' R hR hrest htail

/-- A walk over an append splits at the junction vertex. -/
theorem isWalk_append (edge : α → V × V) :
    ∀ (l₁ l₂ : List α) (a b : V), IsWalk edge a b (l₁ ++ l₂) ↔
      ∃ c, IsWalk edge a c l₁ ∧ IsWalk edge c b l₂
  | [], l₂, a, b => by
      constructor
      · intro h
        exact ⟨a, rfl, by simpa using h⟩
      · rintro ⟨c, rfl, h⟩
        simpa using h
  | x :: rest, l₂, a, b => by
      simp only [List.cons_append]
      change ((edge x).1 = a ∧ IsWalk edge (edge x).2 b (rest ++ l₂)) ↔ _
      rw [isWalk_append edge rest l₂]
      constructor
      · rintro ⟨h1, c, h2, h3⟩
        exact ⟨c, ⟨h1, h2⟩, h3⟩
      · rintro ⟨c, ⟨h1, h2⟩, h3⟩
        exact ⟨h1, c, h2, h3⟩

end Walk

end Multiset
