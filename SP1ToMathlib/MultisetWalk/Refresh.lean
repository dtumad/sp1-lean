module

public import SP1ToMathlib.MultisetWalk.Allocation
import Mathlib.Algebra.Order.Group.Multiset

/-! # Eliminate value-preserving refresh edges from a balanced ledger

Treat each initial record and ordinary push as an opening, and each final record
and ordinary pull as a terminal. The refresh edges strictly increase time, so
`Multiset.Walk.partition_ranked` pairedRest the openings to the terminals by paths
of refreshes. A path preserves value and never decreases time. Redirecting each
terminal to its matched opening removes every refresh, including repeated
occurrences, without changing a single ordinary push. -/

public section

namespace Multiset.Refresh

universe u v

variable {α : Type u} {β : Type v}

section Defs

variable (value : α → β) (time : α → ℕ)

/-- A touch survives elimination with its push unchanged and its pull rewritten to a value-equal
record at a no-later time. -/
@[expose] def EdgeRewrite (orig rewr : α × α) : Prop :=
  rewr.2 = orig.2 ∧ value rewr.1 = value orig.1 ∧ time rewr.1 ≤ time orig.1

/-- A boundary pull survives elimination rewritten to a value-equal record at a no-later time. -/
@[expose] def RecordRewrite (orig rewr : α) : Prop :=
  value rewr = value orig ∧ time rewr ≤ time orig

/-- A refresh touch: the pushed record has the pulled record's value at a strictly later time. -/
@[expose] def IsRefresh (r : α × α) : Prop :=
  value r.1 = value r.2 ∧ time r.1 < time r.2

end Defs

/-- Lift a matching of the pulled records to a matching of whole edges. -/
private theorem rewrite_pulls (value : α → β) (time : α → ℕ)
    {edges : Multiset (α × α)} {pulls : Multiset α}
    (related : Rel (RecordRewrite value time) (edges.map Prod.fst) pulls) :
    ∃ rewritten, Rel (EdgeRewrite value time) edges rewritten ∧
      rewritten.map Prod.fst = pulls ∧ rewritten.map Prod.snd = edges.map Prod.snd := by
  have paired := Multiset.rel_map_left.mp related
  clear related
  induction paired with
  | zero => exact ⟨0, .zero, rfl, rfl⟩
  | @cons edge prior _ _ same _ ih =>
    obtain ⟨rest, pairedRest, sources, targets⟩ := ih
    refine ⟨(prior, edge.2) ::ₘ rest, .cons ⟨rfl, same⟩ pairedRest, ?_, ?_⟩
    · rw [Multiset.map_cons, sources]
    · rw [Multiset.map_cons, Multiset.map_cons, targets]

/-- Remove all refreshes while retaining the initial frontier, the ordinary pushes
and the value of each ordinary and final pull at an equal or earlier time. -/
theorem eliminate (value : α → β) (time : α → ℕ) (init : Multiset α)
    (refreshes edges : Multiset (α × α)) (fin : Multiset α)
    (valid : ∀ r ∈ refreshes, IsRefresh value time r)
    (balanced : init + (edges + refreshes).map Prod.snd = fin + (edges + refreshes).map Prod.fst) :
    ∃ (rewritten : Multiset (α × α)) (final : Multiset α),
      init + rewritten.map Prod.snd = final + rewritten.map Prod.fst ∧
      Rel (EdgeRewrite value time) edges rewritten ∧ Rel (RecordRewrite value time) fin final := by
  rw [map_add, map_add, ← add_assoc, ← add_assoc] at balanced
  have matching := Walk.rel_of_ranked_balance id time (init + edges.map Prod.snd)
    (fin + edges.map Prod.fst) refreshes balanced (fun r hr => (valid r hr).2)
    (flip (RecordRewrite value time)) (fun _ => ⟨rfl, le_rfl⟩)
    (fun r hr _ prior => ⟨prior.1.trans (valid r hr).1, prior.2.trans (valid r hr).2.le⟩)
  obtain ⟨final, pulls, boundary, ordinary, ledger⟩ := rel_add_left.mp (rel_flip.mp matching)
  obtain ⟨rewritten, paired, sources, targets⟩ := rewrite_pulls value time ordinary
  exact ⟨rewritten, final, by rw [targets, sources, ledger], paired, boundary⟩

end Multiset.Refresh
