module

public import SP1Clean.Proofs.Completeness.ProgramOperandProjection
import SP1Clean.Proofs.Completeness.CompiledProgramOpcode
public import SP1Clean.Proofs.Completeness.ReleaseInstructionRows

/-! # The generated ordinary instruction at each mixed ROM fetch

The chronological compiler and the release validity proof identify the same event at the
same tape position. Its complete Program request and opcode therefore come from the
instruction actually decoded from the fixed image.
-/

public section

namespace SP1Clean.TraceGen.MixedProgramFetches
open Semantics Machine Soundness FormalModel.Shard

/-- An ordinary member of a mixed execution supplies its own fetch equality, valid active
input and opcode routing proof. These facts hold even when the same PC recurs. -/
theorem ordinary_fetch {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (run : ReleaseAdmissibleExecution limits SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    {r : CompiledInstructionEvent} (member : .ordinary r ∈ rows) :
    fetch? image (.ordinary r) = some (InstructionProgram.message r.routed.id r.routed.event) ∧
      r.routed.id.Valid r.routed.event ∧
      InstructionProgram.opcode r.routed.id r.routed.event ∈ r.routed.id.route.opcodes.map Opcode.toNat := by
  obtain ⟨compiled,same,size⟩ := admissibleExecution_routeMixedRows run.1
  obtain rfl := Option.some.inj (routed.symm.trans same)
  obtain ⟨cut,atRow⟩ := List.getElem?_of_mem member
  have inside := (List.getElem?_eq_some_iff.mp atRow).1.trans_eq size
  have atEvent := List.getElem?_eq_getElem inside
  cases label : events[cut] with
  | syscall call =>
    rw [label] at atEvent
    obtain ⟨_,_,_,_,_,found⟩ := routeMixedRows?_at routed atEvent
    cases Option.some.inj (atRow.symm.trans found)
  | ordinary =>
    rw [label] at atEvent
    obtain ⟨current,frontier,next,before,step,view,row,proj,built,found⟩ := routeMixedRows?_at routed atEvent
    cases Option.some.inj (found.symm.trans atRow)
    obtain ⟨other,f,replay,reached,_⟩ := admissibleExecution_mixedAccessPrefix run.1 cut
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (reached.symm.trans before))
    have cfg := (run.1.1.frame_prefix replay).1
    refine ⟨ordinary_program run.1.1.1.1.1 run.1.1.1.1.2.1 cfg proj built,?_,InstructionEvent.compiled_opcode_mem proj built⟩
    obtain ⟨s,g,after,v,actual,start,seen,made,finish,_,_,valid⟩ := releaseAdmissibleExecution_compile_from_prefix run atEvent
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (start.symm.trans before))
    rw [mixedAccessPrefix_succ _ _ _ _ atEvent,start] at finish
    simp only [Option.bind_some,mixedAccessStep,emitMixedAccessStep?,step,proj,built,Option.bind_eq_bind,
      Option.some.injEq,Prod.mk.injEq] at finish
    cases finish.1
    cases Option.some.inj (seen.symm.trans proj)
    cases Option.some.inj (made.symm.trans built)
    exact valid

end SP1Clean.TraceGen.MixedProgramFetches
