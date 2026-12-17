/-
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Trace
public import Cslib.Foundations.Semantics.LTS.Basic

/-! # Cutting PolyFun traces with CSLib transitions

The pinned PolyFun has trace concatenation and reachability. A cut also needs the
converse of concatenation. Present each direction and its emitted event as one
CSLib transition, so cuts preserve the complete intermediate state even when the
event alone does not identify the direction. Replace this extension with the
PolyFun trace import when the pin supplies these lemmas.
-/

public section

universe u uA uB w

namespace PFunctor.DynSystem.Labeled

variable {p : PFunctor.{uA, uB}} (m : Labeled.{u, uA, uB, w} p)

/-- The transition relation observed through `m.event`. Each step chooses a direction at the
current position and emits its event. Several directions can emit the same event. -/
def eventLTS : Cslib.LTS m.State m.Event where
  Tr s e t := ∃ d : p.B (m.toDynSystem.expose s),
    m.event s d = e ∧ m.toDynSystem.update s d = t

variable {m}

variable {s t : m.State} {events : List m.Event}

/-- A finite orbit emits the given events exactly when CSLib can follow them between the
same states. Each transition supplies a direction for the corresponding step of the orbit. -/
theorem trace_iff_mTr : m.Trace s events t ↔ m.eventLTS.MTr s events t := by
  constructor
  · rintro ⟨_, orbit, rfl, rfl⟩
    induction orbit with
    | nil => exact .refl
    | step d _ ih => exact .stepL ⟨d, rfl, rfl⟩ ih
  · intro path
    induction path with
    | refl => exact .nil _
    | stepL step _ ih =>
      obtain ⟨d, rfl, rfl⟩ := step
      obtain ⟨_, tail, rfl, rfl⟩ := ih
      exact ⟨_, .step d tail, rfl, rfl⟩

/-- An empty trace has equal endpoints. -/
@[simp] theorem Trace.nil_iff : m.Trace s [] t ↔ s = t :=
  trace_iff_mTr.trans (Cslib.LTS.MTr.nil_iff _ _ _)

/-- A nonempty trace chooses a direction emitting its first event and continues from the
resulting state. -/
theorem Trace.cons_iff {e : m.Event} : m.Trace s (e :: events) t ↔
    ∃ d : p.B (m.toDynSystem.expose s), m.event s d = e ∧
      m.Trace (m.toDynSystem.update s d) events t := by
  simp only [trace_iff_mTr, Cslib.LTS.MTr.cons_iff]
  constructor
  · rintro ⟨_, ⟨d, label, rfl⟩, tail⟩
    exact ⟨d, label, tail⟩
  · rintro ⟨d, label, tail⟩
    exact ⟨_, ⟨d, label, rfl⟩, tail⟩

/-- A trace of a concatenation factors through a state shared by the two traces. -/
theorem Trace.append_iff {first second : List m.Event} :
    m.Trace s (first ++ second) t ↔ ∃ mid, m.Trace s first mid ∧ m.Trace mid second t := by
  simp only [trace_iff_mTr, Cslib.LTS.MTr.append_iff]

/-- Split after `n` events. A cut past the last event leaves an empty suffix. -/
theorem Trace.split (trace : m.Trace s events t) (n : ℕ) :
    ∃ mid, m.Trace s (events.take n) mid ∧ m.Trace mid (events.drop n) t :=
  Trace.append_iff.mp (by simpa only [List.take_append_drop] using trace)

end PFunctor.DynSystem.Labeled
