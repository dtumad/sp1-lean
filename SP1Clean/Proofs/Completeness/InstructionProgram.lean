module

public import SP1Clean.FormalModel.TraceGen.Inputs
public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.Circuits.Channels.BusMessages
public import SP1Clean.Soundness.RowView
public import SP1Clean.Semantics.ISA.InstructionRouting
public import SP1Clean.Math.SP1Field

/-! # Complete Program encoding of a routed ordinary event

The event provides its architectural PC, native opcode and reader operands. Register
and immediate fields use the same four formats as the grounded instruction views.
-/

public section

namespace SP1Clean.TraceGen.InstructionProgram

open SP1Clean.Semantics
open Channels Soundness

/-- The three projections of a packed instruction used by its Program read. -/
structure Fields where
  /-- Native opcode discriminant supplied by the semantic router. -/
  opcode : ℕ
  /-- Canonical three-limb PC. -/
  pc : Vector SP1Field 3
  /-- Architectural register and immediate operands of the chosen reader format. -/
  adapter : Trace.AdapterView SP1Field

/-- Two source registers and one destination in the R-type packing. -/
@[expose] def rtype (e : RTypeEvent) : Fields :=
  ⟨e.opcode,(cpuStateCols e.clk e.pc).pc,(rTypeReaderCols e).toAdapterView⟩

/-- One source register and an immediate in the I-type packing. -/
@[expose] def itype (e : ITypeEvent) : Fields :=
  ⟨e.opcode,(cpuStateCols e.clk e.pc).pc,(iTypeReaderCols e).toAdapterView⟩

/-- The ALU reader selects its third operand from a register or an immediate. -/
@[expose] def alu (e : ALUTypeEvent) : Fields :=
  ⟨e.opcode,(cpuStateCols e.clk e.pc).pc,(aluTypeReaderCols e).toAdapterView⟩

/-- Both immediate words carried by the J-type reader. -/
@[expose] def jtype (e : JTypeEvent) : Fields :=
  ⟨e.opcode,(cpuStateCols e.clk e.pc).pc,(jTypeReaderCols e).toAdapterView⟩

/-- Select the instruction family's PC, opcode and packed operands. -/
@[expose] def fields : (id : InstructionChipId) → id.Event → Fields
  | .add | .sub | .subw | .mul | .divRem => rtype
  | .addi | .jalr | .branch => itype
  | .addw | .bitwise | .lt | .shiftLeft | .shiftRight | .aluX0 => alu
  | .jal | .uType => jtype
  | .loadByte | .loadHalf | .loadWord | .loadDouble | .loadX0
  | .storeByte | .storeHalf | .storeWord | .storeDouble => fun e => itype e.toITypeEvent

/-- Natural opcode of the semantic event in its selected instruction family. -/
@[expose] def opcode (id : InstructionChipId) (e : id.Event) : ℕ := (fields id e).opcode

/-- Encode the PC, opcode and operand view in the verifier's Program message layout. -/
@[expose] def Fields.message (f : Fields) : ProgramMsg SP1Field :=
  ⟨f.pc[0],f.pc[1],f.pc[2],f.opcode,f.adapter.op_a,f.adapter.op_b,f.adapter.op_c,
    f.adapter.op_a_0,f.adapter.imm_b,f.adapter.imm_c⟩

/-- Complete Program payload of the routed event. -/
@[expose] def message (id : InstructionChipId) (e : id.Event) : ProgramMsg SP1Field := (fields id e).message

/-- Successful dispatch proves that its opcode belongs to the selected chip's route. -/
theorem opcode_mem_route {op : Opcode} {x0 : Bool} {id : InstructionChipId} (routed : routeId op x0 = some id) :
    op.toNat ∈ id.route.opcodes.map Opcode.toNat := by
  have selected := List.find?_some routed
  change id.route.claims op x0 = true at selected
  simp only [InstructionRoute.claims,Bool.and_eq_true,List.contains_iff_mem] at selected
  exact List.mem_map_of_mem selected.1

end SP1Clean.TraceGen.InstructionProgram
