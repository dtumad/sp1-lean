module

public import PolyFun.PFunctor.Dynamical.Trace
public import ToClean.Air.CompleteEnsemble

/-! # A flat AIR ensemble realizing a labeled machine

## Gap against upstream

Clean's `Air.Flat.FormalEnsemble` records soundness for a public specification.
`Realizes m ens balance boundary admissible` relates raw acceptance to an admissible
trace of a PolyFun labeled machine. Each public input names the two boundary states.
The admissibility predicate states the semantic resource profile independently of
any rows or compiler outcome.

`Realizes.statement_iff` characterizes acceptance. Its constructive direction
uses a proof-independent `EnsembleCompiler` on the same event tape. Clients that
need only the existential claim can use `Realizes.toCompleteEnsemble`.
-/

public section

open Clean

namespace Clean.Air.Flat

open Air.Flat PFunctor PFunctor.DynSystem

universe uA uB

variable {F : Type} [FiniteField F]
variable {PublicIO : TypeMap} [ProvableType PublicIO]
variable {p : PFunctor.{uA, uB}}

/-- The semantic reading of a public input: an admissible trace between its boundary states. -/
@[expose] def Interpretation (m : Labeled.{0, uA, uB, 0} p) (boundary : PublicIO F → m.State × m.State)
    (admissible : PublicIO F → List m.Event → Prop) (publicInput : PublicIO F)
    (events : List m.Event) : Prop :=
  m.Trace (boundary publicInput).1 events (boundary publicInput).2 ∧ admissible publicInput events

/-- An ensemble realizes a machine: sound and complete for admissible traces at every boundary. -/
structure Realizes (m : Labeled.{0, uA, uB, 0} p) (ens : Ensemble F PublicIO)
    (balance : Balance F)
    (boundary : PublicIO F → m.State × m.State)
    (admissible : PublicIO F → List m.Event → Prop) where
  /-- Every raw accepting witness yields an admissible trace. -/
  sound : ens.Soundness balance (fun _ _ => True)
    (fun publicInput => ∃ events, Interpretation m boundary admissible publicInput events)
  /-- Compile every admissible trace at the same public input. -/
  compiler : EnsembleCompiler ens balance (List m.Event) (Interpretation m boundary admissible)

namespace Realizes

variable {m : Labeled.{0, uA, uB, 0} p} {ens : Ensemble F PublicIO} {balance : Balance F}
  {boundary : PublicIO F → m.State × m.State} {admissible : PublicIO F → List m.Event → Prop}

/-- Forget the compiler while retaining both directions of the public specification. -/
@[expose] def toCompleteEnsemble (r : Realizes m ens balance boundary admissible) :
    CompleteEnsemble F PublicIO balance :=
  r.compiler.toCompleteEnsemble r.sound

/-- Raw acceptance is equivalent to an admissible trace between the boundary states. -/
theorem statement_iff (r : Realizes m ens balance boundary admissible) (publicInput : PublicIO F) :
    (∃ heights, ens.Statement balance publicInput heights) ↔
      ∃ events, m.Trace (boundary publicInput).1 events (boundary publicInput).2 ∧
        admissible publicInput events := by
  simpa only [toCompleteEnsemble, EnsembleCompiler.toCompleteEnsemble, Interpretation, true_and]
    using r.toCompleteEnsemble.statement_iff publicInput

/-- An accepted public input has a reachable boundary. -/
theorem reachable_of_statement (r : Realizes m ens balance boundary admissible) {publicInput : PublicIO F}
    (accepted : ∃ heights, ens.Statement balance publicInput heights) :
    ∃ n, m.toDynSystem.ReachableIn n (boundary publicInput).1 (boundary publicInput).2 := by
  obtain ⟨events, trace, _⟩ := (r.statement_iff publicInput).mp accepted
  exact ⟨events.length, trace.reachableIn⟩

end Realizes

end Clean.Air.Flat
