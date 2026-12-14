module

public import SP1ToMathlib.MultisetWalk

/-! # Walks on a selected subsequence of indexed events -/

@[expose] public section

namespace Multiset.Walk

/-- Selecting edges at indexed cuts yields a walk when the omitted cuts preserve the vertex. -/
theorem of_filterMap_zipIdx {E R V : Type} (edge : R → V × V) (select : E × Nat → Option R)
    (point : Nat → V) (events : List E) (offset : Nat)
    (steps : ∀ i e, events[i]? = some e →
      match select (e,offset + i) with
      | none => point (offset + i) = point (offset + i+1)
      | some r => edge r = (point (offset + i),point (offset + i+1))) :
    IsWalk edge (point offset) (point (offset + events.length)) ((events.zipIdx offset).filterMap select) := by
  induction events generalizing offset with
  | nil => rfl
  | cons e es ih =>
    have first := steps 0 e (by simp)
    simp only [Nat.add_zero] at first
    have tail := ih (offset+1) (fun i x found => by
      have next := steps (i+1) x (by simpa only [List.getElem?_cons_succ] using found)
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using next)
    rw [show offset+1+es.length = offset+(e::es).length by simp; omega] at tail
    rw [List.zipIdx_cons,List.filterMap_cons]
    cases chosen : select (e,offset) with
    | none => rw [chosen] at first; exact first.symm ▸ tail
    | some row =>
      rw [chosen] at first
      exact ⟨congrArg Prod.fst first,(congrArg Prod.snd first).symm ▸ tail⟩

end Multiset.Walk
