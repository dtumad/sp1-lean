module

public import PolyFun.PFunctor.Dynamical.Trace
public import SP1Clean.FormalModel.Shard

/-! # The SP1 shard as a PolyFun labeled machine

The machine specializes the native labeled system to the image's committed program.
Source validity and resource bounds remain separate from the trace.
-/

public section

namespace SP1Clean.FormalModel.Shard

open Semantics Machine PFunctor PFunctor.DynSystem

/-- The full-state SP1 step relation of an image's committed program as a labeled machine. -/
@[expose] def sp1Machine (characteristic : ℕ) (image : ProgramImage) :
    Labeled (executionInterface (policy characteristic image) image.program) :=
  executionMachine (policy characteristic image) image.program

variable {characteristic : ℕ} {image : ProgramImage}

/-- `Executes` is source validity together with a machine trace. -/
theorem executes_iff {source target : ExecutionSnapshot} {events : List ExecutionEvent} :
    Executes characteristic image source target events ↔
      ExecutionSourceValid image source ∧
        (sp1Machine characteristic image).Trace source.realize events target.realize :=
  Iff.rfl

end SP1Clean.FormalModel.Shard
