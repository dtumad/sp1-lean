module

public import SP1Clean.Proofs.Completeness.ProgramOperandEncoding
public import SP1Clean.Proofs.Completeness.InstructionProgram

/-! # Register and ALU Program operands from the ordinary event compiler

All C/B/A register forms share the same ROM fields. Immediate ALU forms select the
signed or zero-extended C operand from the decoded instruction itself.
-/

public section

open Clean

namespace SP1Clean.TraceGen.InstructionEvent
open Circuit Channels LeanRV64D Semantics

private def operands (pc : BitVec 64) (opcode : SP1Field) (rd rs1 : regidx) (c : Word SP1Field) (immediate : SP1Field) : ProgramMsg SP1Field :=
  let p := ProgramTable.pcLimbs pc
  ⟨p[0],p[1],p[2],opcode,regidxVal rd,#v[regidxVal rs1,0,0,0],c,if regidxVal (p := SP1Prime) rd = 0 then 1 else 0,0,immediate⟩

private theorem reg_of_bits (r : regidx) : regidx.Regidx (regidxBits r) = r := by cases r; rfl

private theorem register_decode {decoded : instruction} {c b a : BitVec 5}
    (registers : cbaRegisters? decoded = some (c,b,a)) {pc : BitVec 64} {row : ProgramChip.ProgramRow SP1Field}
    (rom : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) :
    ProgramTable.message row = operands pc row.opcode (.Regidx a) (.Regidx b) #v[regidxVal (.Regidx c),0,0,0] 0 := by
  unfold cbaRegisters? at registers
  split at registers <;> cases registers
  all_goals
    cases Option.some.inj rom
    simp only [reg_of_bits]
    rfl

private theorem zero_bits (a : BitVec 5) : a.toNat = 0 ↔ regidxVal (p := SP1Prime) (.Regidx a) = 0 :=
  packed_zero (.Regidx a)

private theorem word_bits (c : BitVec 5) : Word.ofNat (p := SP1Prime) c.toNat = #v[regidxVal (.Regidx c),0,0,0] :=
  packed_register_word (.Regidx c)

variable {decoded : instruction} {stamped : List StampedTouch} {clock opcode : ℕ} {pc : BitVec 64} {row : ProgramChip.ProgramRow SP1Field}

/-- An actual R-type event reads the PC, three register operands and flags of its decoded ROM row. -/
theorem rtype_program {e : RTypeEvent}
    (built : rTypeEvent? decoded stamped clock pc.toNat opcode = some e)
    (rom : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (code : row.opcode = (opcode : SP1Field)) :
    (InstructionProgram.rtype e).message = ProgramTable.message row := by
  unfold rTypeEvent? at built
  obtain ⟨⟨c,b,a⟩,registers,built⟩ := Option.bind_eq_some_iff.mp built
  rw [register_decode registers rom,code]
  repeat' split at built
  all_goals cases built
  simp only [InstructionProgram.rtype,InstructionProgram.Fields.message,rTypeEventOf,rTypeReaderCols,
    Circuits.Types.RTypeReader.toAdapterView,
    operands,packed_pc,zero_bits]
  rfl

private theorem alu_register_program {e : ALUTypeEvent}
    (built : aluRegisterEvent? decoded stamped clock pc.toNat opcode = some e)
    (rom : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (code : row.opcode = (opcode : SP1Field)) :
    (InstructionProgram.alu e).message = ProgramTable.message row := by
  unfold aluRegisterEvent? at built
  obtain ⟨⟨c,b,a⟩,registers,built⟩ := Option.bind_eq_some_iff.mp built
  rw [register_decode registers rom,code]
  repeat' split at built
  all_goals cases built
  simp only [InstructionProgram.alu,InstructionProgram.Fields.message,aluTypeReaderCols,Circuits.Types.ALUTypeReader.toAdapterView,
    operands,packed_pc,zero_bits,word_bits,Nat.cast_zero]
  rfl

private theorem alu_immediate {rs1 rd : regidx} {imm : BitVec 64} {e : ALUTypeEvent}
    (built : aluImmediateEventOf? stamped clock pc.toNat opcode rs1 rd imm = some e) :
    (InstructionProgram.alu e).message = operands pc opcode rd rs1 (Word.ofBitVec64 imm) 1 := by
  unfold aluImmediateEventOf? at built
  repeat' split at built
  all_goals cases built
  simp only [InstructionProgram.alu,InstructionProgram.Fields.message,aluTypeReaderCols,Circuits.Types.ALUTypeReader.toAdapterView,
    operands,packed_pc,packed_zero,packed_register,Word.ofNat_toNat,Nat.cast_one]

/-- The ALU event carries its decoded register or immediate C word, with the original discriminator. -/
theorem alu_program {e : ALUTypeEvent}
    (built : aluTypeEvent? decoded stamped clock pc.toNat opcode = some e)
    (rom : instrToProgramRow (ProgramTable.pcLimbs pc) decoded = some row) (code : row.opcode = (opcode : SP1Field)) :
    (InstructionProgram.alu e).message = ProgramTable.message row := by
  unfold aluTypeEvent? at built
  split at built
  all_goals first | exact alu_register_program built rom code | rw [alu_immediate built,← code]; cases Option.some.inj rom; rfl

end SP1Clean.TraceGen.InstructionEvent
