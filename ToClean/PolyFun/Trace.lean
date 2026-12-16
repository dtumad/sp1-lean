/-
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Trace

/-! # Cutting the event trace of a labeled machine

PolyFun supplies composition and reachability for labeled traces. Recovering a
step or cutting a trace also needs the converse of composition. A label need
not determine its direction, so each nonempty trace supplies some direction
that emits its first label. Both pieces of a cut share the whole state.
-/

public section

universe u uA uB w

namespace PFunctor.DynSystem.Labeled

variable {p : PFunctor.{uA, uB}} {m : Labeled.{u, uA, uB, w} p}
  {s t : m.State} {e : m.Event} {xs ys : List m.Event}

/-- An empty trace preserves the state. -/
theorem Trace.nil_iff : m.Trace s [] t ↔ s = t := by
  constructor
  · rintro ⟨_, path, events, endpoint⟩
    cases path with
    | nil => exact endpoint
    | step => cases events
  · rintro rfl
    exact .nil _

/-- Recover one direction and leave the remaining labels on the successor. -/
theorem Trace.cons_iff : m.Trace s (e :: xs) t ↔
    ∃ d : p.B (m.toDynSystem.expose s), m.event s d = e ∧
      m.Trace (m.toDynSystem.update s d) xs t := by
  constructor
  · rintro ⟨_, path, events, endpoint⟩
    cases path with
    | nil => cases events
    | step d tail =>
      have labels : m.event s d :: tail.events m.event = e :: xs := events
      obtain ⟨rfl, rfl⟩ := List.cons.inj labels
      exact ⟨d, rfl, _, tail, rfl, endpoint⟩
  · rintro ⟨d, rfl, _, tail, rfl, rfl⟩
    exact ⟨_, .step d tail, rfl, rfl⟩

/-- Concatenation of event lists is relational composition through a shared state. -/
theorem Trace.append_iff : m.Trace s (xs ++ ys) t ↔
    ∃ mid, m.Trace s xs mid ∧ m.Trace mid ys t := by
  constructor
  · intro h
    induction xs generalizing s with
    | nil => exact ⟨s, .nil s, h⟩
    | cons e es ih =>
      obtain ⟨d, rfl, tail⟩ := Trace.cons_iff.mp h
      obtain ⟨mid, left, right⟩ := ih tail
      exact ⟨mid, Trace.cons_iff.mpr ⟨d, rfl, left⟩, right⟩
  · rintro ⟨_, left, right⟩
    exact left.append right

/-- A cut past the last event leaves an empty suffix. -/
theorem Trace.split (h : m.Trace s xs t) (n : ℕ) :
    ∃ mid, m.Trace s (xs.take n) mid ∧ m.Trace mid (xs.drop n) t :=
  Trace.append_iff.mp (by simpa using h)

end PFunctor.DynSystem.Labeled
