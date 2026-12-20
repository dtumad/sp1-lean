module

import SP1Clean.Proofs.Completeness.ProgramImmediateOperands
public import SP1Clean.Proofs.Completeness.ProgramRegisterOperands
public import SP1Clean.Proofs.Completeness.MixedProgramFetches

/-! # From the chronological operand compiler to the official fetched Program message

The dispatch key identifies the opcode and each native reader family accounts for its own
operand packing. The resulting fetch agrees with the verifier-fixed ROM at the same PC.
-/

public section

open Clean

namespace SP1Clean.TraceGen
open Circuit Semantics Machine LeanRV64D

private theorem event_program {id : InstructionChipId} {decoded : instruction} {stamped : List StampedTouch}
    {clock opcode : ℕ} {pc : BitVec 64} {e : id.Event} {row : ProgramChip.ProgramRow SP1Field}
    (built : InstructionEvent.instructionEventFor? id decoded stamped clock pc.toNat opcode = some e)
    (rom : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (code : row.opcode = (opcode : SP1Field)) :
    InstructionProgram.message id e = ProgramTable.message row := by
  cases id with
  | add | sub | subw | mul | divRem => exact InstructionEvent.rtype_program built rom code
  | addi | jalr | branch => exact InstructionEvent.itype_program built rom code
  | addw | bitwise | lt | shiftLeft | shiftRight | aluX0 => exact InstructionEvent.alu_program built rom code
  | jal | uType => exact InstructionEvent.jtype_program built rom code
  | loadByte | loadHalf | loadWord | loadDouble | loadX0 | storeByte | storeHalf | storeWord | storeDouble =>
    exact InstructionEvent.memory_program built rom code

/-- Every generated ordinary payload has the same complete register and immediate fields as its
authenticated fetch, including register zero, repeated operands and every jump/branch width. -/
theorem MixedProgramFetches.ordinary_program {image : ProgramImage} (valid : image.Valid) (decodable : image.Decodable)
    {located : LocatedTransition} (configured : SailConfigured located.source) {view : SP1TransitionView}
    (projected : projectSP1Transition? image.program located = some view) {frontier : AccessFrontier}
    {clock : ℕ} {compiled : CompiledInstructionEvent} (generated : compileInstructionEvent? view frontier clock = some compiled) :
    fetch? image (.ordinary compiled) = some (InstructionProgram.message compiled.routed.id compiled.routed.event) := by
  obtain ⟨row,rom,fetch⟩ := projected_fetch valid decodable configured projected generated
  obtain ⟨key,read,op,_,_⟩ := instrToProgramRow'_route_agreement rom
  obtain rfl := Option.some.inj (read.symm.trans (projectSP1Transition?_components projected).2.2.2.2.1)
  obtain ⟨_,_,_,built,rfl⟩ := compileInstructionEvent?_components generated
  exact fetch.trans (congrArg some (event_program built (instrToProgramRow'_some rom) op).symm)

end SP1Clean.TraceGen
