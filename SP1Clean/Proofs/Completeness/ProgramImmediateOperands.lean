module

public import SP1Clean.Proofs.Completeness.ProgramOperandEncoding
public import SP1Clean.Proofs.Completeness.InstructionProgram

/-! # Immediate, control-flow and memory Program operands of compiled events

The field message preserves the full immediate width of each instruction. Branches and stores
select their A and B registers in the order specified by the ROM projection.
-/

public section

open Clean

namespace SP1Clean.TraceGen.InstructionEvent
open Circuit Semantics LeanRV64D InstructionProgram

attribute [local simp] packed_pc packed_register packed_zero Word.ofNat_toNat
  Fields.message InstructionProgram.itype InstructionProgram.jtype ProgramTable.message
  iTypeReaderCols jTypeReaderCols Circuits.Types.ITypeReader.toAdapterView Circuits.Types.JTypeReader.toAdapterView

/-- The I-type packer covers immediate ALU instructions, JALR and the signed branch offset. -/
theorem itype_program {decoded : instruction} {stamped : List StampedTouch} {clock opcode : ℕ}
    {pc : BitVec 64} {event : ITypeEvent} {row : ProgramChip.ProgramRow SP1Field}
    (built : iTypeEvent? decoded stamped clock pc.toNat opcode = some event)
    (projected : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (op : row.opcode = (opcode : SP1Field)) :
    (InstructionProgram.itype event).message = ProgramTable.message row := by
  unfold iTypeEvent? at built
  split at built <;> try contradiction
  all_goals
    unfold iOperands? at built
    repeat' split at built
    all_goals cases built
    all_goals cases Option.some.inj projected
    all_goals simp_all [sextNat]

private theorem packed_utype (imm : BitVec 20) :
    Word.ofNat (p := SP1Prime) (utypeImmediateNat imm) = Word.ofBitVec64 ((imm.signExtend 64) <<< 12) :=
  Word.ofNat_toNat _

private theorem packed_null : Word.ofNat (p := SP1Prime) 0 = #v[0,0,0,0] := by rfl

/-- JAL keeps its signed displacement in B. Both U-type operands carry the full shifted immediate. -/
theorem jtype_program {decoded : instruction} {stamped : List StampedTouch} {clock opcode : ℕ}
    {pc : BitVec 64} {event : JTypeEvent} {row : ProgramChip.ProgramRow SP1Field}
    (built : jTypeEvent? decoded stamped clock pc.toNat opcode = some event)
    (projected : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (op : row.opcode = (opcode : SP1Field)) :
    (InstructionProgram.jtype event).message = ProgramTable.message row := by
  unfold jTypeEvent? at built
  repeat' split at built
  all_goals cases built
  all_goals cases Option.some.inj projected
  all_goals simp_all [packed_utype,packed_null]

/-- The memory event keeps the ROM register order and sign extends its twelve-bit displacement. -/
theorem memory_program {decoded : instruction} {stamped : List StampedTouch} {clock opcode : ℕ}
    {pc : BitVec 64} {event : MemoryEvent} {row : ProgramChip.ProgramRow SP1Field}
    (built : memoryEvent? decoded stamped clock pc.toNat opcode = some event)
    (projected : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (op : row.opcode = (opcode : SP1Field)) :
    (InstructionProgram.itype event.toITypeEvent).message = ProgramTable.message row := by
  unfold memoryEvent? at built
  repeat' split at built
  all_goals cases built
  all_goals cases Option.some.inj projected
  all_goals simp_all [memoryOperands,sextNat]

end SP1Clean.TraceGen.InstructionEvent
