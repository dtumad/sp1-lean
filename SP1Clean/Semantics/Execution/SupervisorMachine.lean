module

public import SP1Clean.Semantics.Host.KeccakExecution
public import SP1Clean.Semantics.Execution.ExecutionEncoding
public import ToClean.PolyFun.Trace

/-! # The supervisor execution profile as a labeled PolyFun machine -/

@[expose] public section

namespace SP1Clean.Semantics.Keccak
open Machine Semantics PFunctor PFunctor.DynSystem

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

/-- The first step of a supervisor trace must carry the actual instruction encoding. -/
theorem trace_cons_iff (policy : HostPolicy) (program : GuestProgram) (s t : ExecutionState)
    (label : ExecutionEvent) (rest : List ExecutionEvent) :
    (machine policy program).Trace s (label :: rest) t ↔ ∃ mid,
      supervisorStep policy program s label mid ∧ eventEncodedAt program s label ∧
      (machine policy program).Trace mid rest t := by
  refine (DynSystem.Labeled.Trace.cons_iff (m := machine policy program)
    (s := s) (t := t) (e := label) (events := rest)).trans ?_
  constructor
  · rintro ⟨d, rfl, tail⟩
    exact ⟨d.target, d.step, d.encoded, tail⟩
  · rintro ⟨mid, step, encoded, tail⟩
    exact ⟨⟨label, mid, step, encoded⟩, rfl, tail⟩

end SP1Clean.Semantics.Keccak
