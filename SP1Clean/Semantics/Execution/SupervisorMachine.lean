module

public import SP1Clean.Semantics.Host.KeccakExecution
public import SP1Clean.Semantics.Execution.ExecutionEncoding
public import PolyFun.PFunctor.Dynamical.Trace

/-! # The supervisor execution profile as a labeled PolyFun machine -/

@[expose] public section

namespace SP1Clean.Semantics.Keccak
open Machine Soundness.Target PFunctor PFunctor.DynSystem

/-- The native profile checks the instruction encoding at the source of each actual step. -/
structure Direction (policy : HostPolicy) (program : GuestProgram) (source : ExecutionState) where
  /-- Event observed on this step. -/
  label : ExecutionEvent
  /-- Complete execution state after retirement. -/
  target : ExecutionState
  /-- Evidence for the labeled supervisor transition. -/
  step : supervisorStep policy program source label target
  /-- Native encoding and active clock phase at the source. -/
  encoded : eventEncodedAt program source label

/-- Complete execution states with encoded supervisor steps as directions. -/
def interface (policy : HostPolicy) (program : GuestProgram) : PFunctor where
  A := ExecutionState
  B := Direction policy program

/-- Labeled PolyFun machine that follows each supervisor step to its target. -/
def machine (policy : HostPolicy) (program : GuestProgram) : Labeled (interface policy program) where
  State := ExecutionState
  toDynSystem := DynSystem.mk' id (fun _ d => d.target)
  Event := ExecutionEvent
  event := fun _ d => d.label

theorem trace_nil_iff (policy : HostPolicy) (program : GuestProgram) (s t : ExecutionState) :
    (machine policy program).Trace s [] t ↔ s = t := by
  constructor
  · rintro ⟨n, path, labels, endpoint⟩
    cases path with
    | nil => exact endpoint
    | step d tail => cases labels
  · rintro rfl
    exact .nil _

theorem trace_cons_iff (policy : HostPolicy) (program : GuestProgram) (s t : ExecutionState)
    (label : ExecutionEvent) (rest : List ExecutionEvent) :
    (machine policy program).Trace s (label :: rest) t ↔ ∃ mid,
      supervisorStep policy program s label mid ∧ eventEncodedAt program s label ∧
      (machine policy program).Trace mid rest t := by
  constructor
  · rintro ⟨n, path, labels, endpoint⟩
    cases path with
    | nil => cases labels
    | step d tail =>
      have eq : d.label :: tail.events (machine policy program).event = label :: rest := labels
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨d.target, d.step, d.encoded, _, tail, rfl, endpoint⟩
  · rintro ⟨mid, step, encoded, n, tail, rfl, rfl⟩
    exact ⟨_, .step (⟨label, mid, step, encoded⟩ : Direction policy program s) tail, rfl, rfl⟩

end SP1Clean.Semantics.Keccak
