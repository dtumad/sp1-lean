module

public import CleanArkLib.Machine
public import ToClean.Examples.Counter

/-! # An exact table language for a bounded natural counter

The public height is unrestricted. Acceptance forces both the semantic bound and
one physical row per event. The machine has a real static lookup on each increment.
-/

@[expose] public section

open Clean hiding Table

namespace CleanArkLib.Counter
open Air.Flat Air.Flat.CounterExample EnsembleWiring

/-- The installed counter has one transition table and no padding. -/
def shape (n : Nat) : Vector Nat ensemble.tables.length := #v[n]

/-- The execution compiled from a given trace satisfies the relation at its declared height. -/
theorem compiled {input : fieldPair F} {events : List Event} {w : EnsembleWitness ensemble}
    (built : compile input events = some w) :
    Interpretation machine boundary admissible input events ∧
      (TableSystem.system description).satisfies (shape events.length) input () (w.tables.map Table.table) := by
  obtain ⟨run, sat⟩ := TableSystem.compiled_satisfies description compiler built
  obtain ⟨recovered, checked, count⟩ := trace_of_statement
    ((TableSystem.exists_satisfies_iff_statement description (heights w) input).mp ⟨_, sat⟩)
  have lengths : recovered.length = events.length :=
    Nat.add_left_cancel ((trace_length checked.1).symm.trans (trace_length run.1))
  have same : heights w = shape events.length := Vector.toList_inj.mp (by rw [count, lengths]; rfl)
  exact ⟨run, same ▸ sat⟩

/-- With an arbitrary public height, even the empty trace and the terminal boundary are exact. -/
theorem language_iff (input : fieldPair F) (n : Nat) :
    (∃ arrays, (TableSystem.system description).satisfies (shape n) input () arrays) ↔
      ∃ events, Interpretation machine boundary admissible input events ∧ events.length = n := by
  constructor
  · intro accepted
    obtain ⟨events, run, rows⟩ := trace_of_statement
      ((TableSystem.exists_satisfies_iff_statement description (shape n) input).mp accepted)
    exact ⟨events, run, (List.cons.inj (show [n] = [events.length] from rows)).1.symm⟩
  · rintro ⟨events, run, rfl⟩
    obtain ⟨w, built⟩ := compile_complete input events run
    exact ⟨_, (compiled built).2⟩

/-- Satisfiability forces the exact natural endpoint, independently of the field equation. -/
theorem endpoints {input : fieldPair F} {n : Nat} {arrays : List (List (Array F))}
    (sat : (TableSystem.system description).satisfies (shape n) input () arrays) :
    input.2.val = input.1.val + n ∧ input.2.val ≤ 15 := by
  obtain ⟨events, ⟨run, _, bound, _⟩, rfl⟩ := (language_iff input n).mp ⟨arrays, sat⟩
  exact ⟨trace_length run, bound⟩

end CleanArkLib.Counter
