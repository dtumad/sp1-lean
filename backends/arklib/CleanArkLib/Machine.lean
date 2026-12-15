module

public import CleanArkLib.Slots
public import ToClean.Air.Realizes

/-! # From a realized machine to exact ArkLib tables

A realization supplies the semantic directions. The adapter preserves the public header,
height vector and every physical cell, including row order. Only the language corollary
forgets the heights.
-/

public section

namespace CleanArkLib.TableSystem
open Air.Flat EnsembleWiring PFunctor PFunctor.DynSystem

universe uA uB

variable {F : Type} [FiniteField F] [ComputableRingChar F] {P : TypeMap} [ProvableType P]
  {ens : Ensemble F P} (d : EnsembleCheck ens)

/-- A satisfying assignment is exactly the projection of a valid native witness. -/
theorem satisfies_iff_valid (hs : Vector Nat ens.tables.length) (header : P F)
    (arrays : List (List (Array F))) :
    (system d).satisfies hs header () arrays ↔
      ∃ w : EnsembleWitness ens, w.Valid .logUp header ∧ heights w = hs ∧
        w.tables.map Table.table = arrays := by
  rw [satisfies_iff_native]
  apply exists_congr
  intro w
  rw [WitnessGeneration.assembleCells?_eq_some_iff, d.checkWitness_iff]
  unfold EnsembleWitness.Valid
  tauto

/-- The compiler supplies the very cells that satisfy the table constraints. -/
theorem compiled_satisfies {E : Type} {executes : P F → E → Prop}
    (compiler : EnsembleCompiler ens .logUp E executes) {header : P F} {events : E}
    {w : EnsembleWitness ens} (compiled : compiler.compile header events = some w) :
    executes header events ∧ (system d).satisfies (heights w) header () (w.tables.map Table.table) := by
  obtain ⟨run, valid⟩ := compiler.sound header events w compiled
  exact ⟨run, (satisfies_iff_valid d ..).mpr ⟨w, valid, rfl, rfl⟩⟩

/-- The public height vector is retained in both directions. -/
theorem exists_satisfies_iff_statement (hs : Vector Nat ens.tables.length) (header : P F) :
    (∃ arrays, (system d).satisfies hs header () arrays) ↔ ens.Statement .logUp header hs.toList := by
  constructor
  · rintro ⟨arrays, sat⟩
    obtain ⟨w, valid, rfl, _⟩ := (satisfies_iff_valid d ..).mp sat
    exact valid.statement
  · rintro ⟨fit, w, input, shape, rows, ledgers⟩
    have same : heights w = hs := Vector.toList_inj.mp shape
    exact ⟨_, (satisfies_iff_valid d ..).mpr ⟨w, ⟨shape.symm ▸ fit, input, rows, ledgers⟩, same, rfl⟩⟩

/-- With heights existentially quantified the tables recognize the realized machine's language. -/
theorem language_iff {p : PFunctor.{uA, uB}} {m : Labeled.{0, uA, uB, 0} p}
    {boundary : P F → m.State × m.State} {admissible : P F → List m.Event → Prop}
    (r : Realizes m ens .logUp boundary admissible) (header : P F) :
    (∃ hs arrays, (system d).satisfies hs header () arrays) ↔
      ∃ events, Interpretation m boundary admissible header events := by
  constructor
  · rintro ⟨hs, sat⟩
    exact r.sound header _ trivial ((exists_satisfies_iff_statement d hs header).mp sat)
  · rintro ⟨events, run⟩
    obtain ⟨w, compiled⟩ := r.compiler.complete header events run
    exact ⟨_, _, (compiled_satisfies d r.compiler compiled).2⟩

namespace Slots
open SlotEnsemble

/-- A compiler covers a public budget if every returned witness for that header
fits. This is a property of the implementation. It never restricts admissibility. -/
@[expose] def Covers {E : Type} {executes : P F → E → Prop}
    (compiler : EnsembleCompiler ens .logUp E executes) (caps : Vector Nat ens.tables.length)
    (header : P F) : Prop :=
  ∀ events w, compiler.compile header events = some w → Fits w caps

/-- Private heights can be hidden inside a verifier-chosen allocation. Unlike
the public-height theorem, the capacity vector is fixed on both sides. -/
theorem language_iff {p : PFunctor.{uA, uB}} {m : Labeled.{0, uA, uB, 0} p}
    {boundary : P F → m.State × m.State} {admissible : P F → List m.Event → Prop}
    (r : Realizes m ens .logUp boundary admissible) (free : LookupFree ens.tables)
    (caps : Vector Nat ens.tables.length) (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (header : P F) (coverage : Covers r.compiler caps header) :
    (∃ cells, (system ens).satisfies caps header () cells) ↔
      ∃ events, Interpretation m boundary admissible header events := by
  constructor
  · rintro ⟨cells, accepted⟩
    obtain ⟨same, _, w, built, checked⟩ := (satisfies_iff_native ens caps free bounded header cells).mp accepted
    have input := ((WitnessGeneration.assembleCells?_eq_some_iff ..).mp built).1.trans same
    obtain ⟨counts, rows, channels⟩ := (EnsembleCheck.checkWitness_iff ..).mp checked
    exact r.sound header _ trivial ⟨counts, w, input, rfl, rows, channels⟩
  · rintro ⟨events, run⟩
    obtain ⟨w, compiled⟩ := r.compiler.complete header events run
    obtain ⟨counts, input, rows, channels⟩ := (r.compiler.sound header events w compiled).2
    exact ⟨_, (packed_iff ens caps free bounded w (coverage events w compiled) header).mpr
      ⟨input, (EnsembleCheck.checkWitness_iff ..).mpr ⟨counts, rows, channels⟩⟩⟩

end Slots

end CleanArkLib.TableSystem
