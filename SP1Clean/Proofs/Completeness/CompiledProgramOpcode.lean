module

public import SP1Clean.Proofs.Completeness.InstructionEvent
public import SP1Clean.Proofs.Completeness.InstructionProgram

/-! # The natural opcode retained by a compiled instruction

Each adapter constructor copies the selected opcode into its typed event. When the
transition was projected from Sail, this selects an opcode of the physical chip.
-/

public section

namespace SP1Clean.TraceGen.InstructionEvent
open LeanRV64D Semantics Soundness Soundness.Target

private theorem packed_opcode {id : InstructionChipId} {decoded : instruction} {stamped : List StampedTouch}
    {clock pc op : ℕ} {e : id.Event} (built : instructionEventFor? id decoded stamped clock pc op = some e) :
    InstructionProgram.opcode id e = op := by
  have reg {r : RTypeEvent} (made : rTypeEvent? decoded stamped clock pc op = some r) : r.opcode = op := by
    unfold rTypeEvent? at made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    repeat' split at made
    all_goals cases made
    all_goals rfl
  have aluReg {r : ALUTypeEvent} (made : aluRegisterEvent? decoded stamped clock pc op = some r) : r.opcode = op := by
    unfold aluRegisterEvent? at made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    repeat' split at made
    all_goals cases made
    all_goals rfl
  have aluImm {rs rd : regidx} {imm : BitVec 64} {r : ALUTypeEvent}
      (made : aluImmediateEventOf? stamped clock pc op rs rd imm = some r) : r.opcode = op := by
    unfold aluImmediateEventOf? at made
    repeat' split at made
    all_goals cases made
    all_goals rfl
  have alu {r : ALUTypeEvent} (made : aluTypeEvent? decoded stamped clock pc op = some r) : r.opcode = op := by
    unfold aluTypeEvent? at made
    split at made <;> first | exact aluImm made | exact aluReg made
  have operands {width : ℕ} {rs rd : regidx} {imm : BitVec width} {r : ITypeEvent}
      (made : iOperands? stamped clock pc op rs rd imm = some r) : r.opcode = op := by
    unfold iOperands? at made
    repeat' split at made
    all_goals cases made
    all_goals rfl
  have imm {r : ITypeEvent} (made : iTypeEvent? decoded stamped clock pc op = some r) : r.opcode = op := by
    unfold iTypeEvent? at made
    split at made <;> first | exact operands made | cases made
  have jump {r : JTypeEvent} (made : jTypeEvent? decoded stamped clock pc op = some r) : r.opcode = op := by
    unfold jTypeEvent? at made
    repeat' split at made
    all_goals cases made
    all_goals rfl
  have memory {r : MemoryEvent} (made : memoryEvent? decoded stamped clock pc op = some r) : r.opcode = op := by
    unfold memoryEvent? at made
    repeat' split at made
    all_goals cases made
    all_goals rfl
  cases id <;> first | exact reg built | exact alu built | exact imm built | exact jump built | exact memory built

/-- Successful packing retains the route's opcode before any field encoding. -/
theorem compiled_opcode {view : SP1TransitionView} {frontier : AccessFrontier} {clk : ℕ} {compiled : CompiledInstructionEvent}
    (generated : compileInstructionEvent? view frontier clk = some compiled) :
    InstructionProgram.opcode compiled.routed.id compiled.routed.event = view.routeKey.opcode.toNat := by
  obtain ⟨_,_,_,built,rfl⟩ := compileInstructionEvent?_components generated
  exact packed_opcode built

/-- The actual projected instruction supplies the allowed opcode of its physical native reader. -/
theorem compiled_opcode_mem {program : GuestProgram} {located : Machine.LocatedTransition} {view : SP1TransitionView}
    (projected : projectSP1Transition? program located = some view) {frontier : AccessFrontier} {clk : ℕ}
    {compiled : CompiledInstructionEvent} (generated : compileInstructionEvent? view frontier clk = some compiled) :
    InstructionProgram.opcode compiled.routed.id compiled.routed.event ∈ compiled.routed.id.route.opcodes.map Opcode.toNat := by
  rw [compiled_opcode generated,compileInstructionEvent?_route generated]
  obtain ⟨_,_,_,_,key,selected,_⟩ := projectSP1Transition?_components projected
  rw [instructionRouteId,key,Option.bind_some] at selected
  exact InstructionProgram.opcode_mem_route selected

end SP1Clean.TraceGen.InstructionEvent
