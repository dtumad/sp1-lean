module

public import SP1Clean.Semantics.Sail.GuestProgram
public import SP1Clean.Semantics.Sail.ExecutionFootprint
public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.Semantics.Transition.AccessSchedule

/-! # Packing decoded instruction operands into chronological execution events

The semantic compiler fills one native adapter event using the genuine Sail instruction
and its scheduled register and memory accesses. The Program proof uses the same constructors
to relate the packed register and immediate operands to the committed ROM.
-/

public section

namespace SP1Clean.TraceGen.InstructionEvent
open Sail LeanRV64D LeanRV64D.Functions Semantics

/-- Preserve the decoded immediate width: branches use thirteen bits, while I-type and memory
operands use twelve. Narrowing before sign extension changes valid branch targets. -/
@[expose] def sextNat {width : ℕ} (immediate : BitVec width) : ℕ :=
  (immediate.signExtend 64).toNat

/-- The shifted, sign-extended U-type immediate stored in both Program operands. -/
@[expose] def utypeImmediateNat (immediate : BitVec 20) : ℕ :=
  ((immediate.signExtend 64) <<< 12).toNat

/-! ## Adapter-family event constructors -/

/-- Extract the register indices of a C/B/A-shaped instruction. -/
@[expose] def cbaRegisters? : instruction → Option (BitVec 5 × BitVec 5 × BitVec 5)
  | .RTYPE (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .RTYPEW (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .MUL (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .MULW (rs2, rs1, rd) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .DIV (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .DIVW (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .REM (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | .REMW (rs2, rs1, rd, _) => some (regidxBits rs2, regidxBits rs1, regidxBits rd)
  | _ => none

/-- Pack an R-type row once its register indices and three stamped reads are known. -/
@[expose] def rTypeEventOf (registers : BitVec 5 × BitVec 5 × BitVec 5)
    (c b a : StampedTouch) (clk pc opcode : ℕ) : RTypeEvent where
  clk := clk
  pc := pc
  opcode := opcode
  opA := registers.2.2.toNat
  opB := registers.2.1.toNat
  opC := registers.1.toNat
  b := b.touch.pulled.toNat
  c := c.touch.pulled.toNat
  prevA := a.touch.pulled.toNat
  prevTsA := a.previous
  prevTsB := b.previous
  prevTsC := c.previous

/-- R-type adapter validity depends on the slots and prior times of the three reads.
The caller separately justifies the opcode, program and memory transitions. -/
theorem rTypeEventOf_wellFormed {registers : BitVec 5 × BitVec 5 × BitVec 5}
    {c b a : StampedTouch} {clk pc opcode : ℕ}
    (phase : clk % 8 = 1) (pcBound : pc < 2 ^ 48) (nonzero : registers.2.2.toNat ≠ 0)
    (cSlot : c.touch.slot = .opC) (bSlot : b.touch.slot = .opB) (aSlot : a.touch.slot = .opA)
    (ordered : ∀ touch ∈ [c, b, a], touch.previous < touch.current clk) :
    (rTypeEventOf registers c b a clk pc opcode).WellFormed := by
  have cTime := ordered c (by simp)
  have bTime := ordered b (by simp)
  have aTime := ordered a (by simp)
  simp only [StampedTouch.current, PlannedTouch.recordTime, cSlot, bSlot, aSlot,
    AccessSlot.recordOffset_opC, AccessSlot.recordOffset_opB, AccessSlot.recordOffset_opA] at cTime bTime aTime
  exact ⟨phase, pcBound, registers.2.2.isLt, registers.2.1.isLt, registers.1.isLt, nonzero,
    b.touch.pulled.isLt, c.touch.pulled.isLt, a.touch.pulled.isLt, aTime, bTime, cTime⟩

/-- Build an R-type family event from the canonical C/B/A stamped shape. -/
@[expose] def rTypeEvent? (decoded : instruction) (stamped : List StampedTouch)
    (clk pc opcode : ℕ) : Option RTypeEvent := do
  let registers ← cbaRegisters? decoded
  match stamped with
  | [c, b, a] =>
      match c.touch.slot, b.touch.slot, a.touch.slot with
      | .opC, .opB, .opA => pure (rTypeEventOf registers c b a clk pc opcode)
      | _, _, _ => none
  | _ => none

/-- Build the register-register form of the ALU-type family. -/
@[expose] def aluRegisterEvent? (decoded : instruction) (stamped : List StampedTouch)
    (clk pc opcode : ℕ) : Option ALUTypeEvent := do
  let registers ← cbaRegisters? decoded
  match stamped with
  | [c, b, a] =>
      match c.touch.slot, b.touch.slot, a.touch.slot with
      | .opC, .opB, .opA =>
          pure
            { clk := clk
              pc := pc
              opcode := opcode
              opA := registers.2.2.toNat
              opB := registers.2.1.toNat
              opC := registers.1.toNat
              immC := 0
              b := b.touch.pulled.toNat
              c := c.touch.pulled.toNat
              prevA := a.touch.pulled.toNat
              prevTsA := a.previous
              prevTsB := b.previous
              prevTsC := c.previous }
      | _, _, _ => none
  | _ => none

/-- Build the immediate-C form of the ALU-type family. -/
@[expose] def aluImmediateEventOf? (stamped : List StampedTouch) (clk pc opcode : ℕ)
    (rs1 rd : regidx) (immediate : BitVec 64) : Option ALUTypeEvent :=
  match stamped with
  | [b, a] =>
      match b.touch.slot, a.touch.slot with
      | .opB, .opA =>
          some
            { clk := clk
              pc := pc
              opcode := opcode
              opA := (regidxBits rd).toNat
              opB := (regidxBits rs1).toNat
              opC := immediate.toNat
              immC := 1
              b := b.touch.pulled.toNat
              c := 0
              prevA := a.touch.pulled.toNat
              prevTsA := a.previous
              prevTsB := b.previous
              prevTsC := 0 }
      | _, _ => none
  | _ => none

/-- Build whichever ALU-type shape the decoded instruction carries. -/
@[expose] def aluTypeEvent? (decoded : instruction) (stamped : List StampedTouch)
    (clk pc opcode : ℕ) : Option ALUTypeEvent :=
  match decoded with
  | .ITYPE (imm, rs1, rd, _) =>
      aluImmediateEventOf? stamped clk pc opcode rs1 rd (imm.signExtend 64)
  | .SHIFTIOP (shamt, rs1, rd, _) =>
      aluImmediateEventOf? stamped clk pc opcode rs1 rd (shamt.setWidth 64)
  | .SHIFTIWOP (shamt, rs1, rd, _) =>
      aluImmediateEventOf? stamped clk pc opcode rs1 rd (shamt.setWidth 64)
  | .ADDIW (imm, rs1, rd) =>
      aluImmediateEventOf? stamped clk pc opcode rs1 rd (imm.signExtend 64)
  | other => aluRegisterEvent? other stamped clk pc opcode

/-- Preserve the decoded immediate width on the two-register I/branch adapter. -/
@[expose] def iOperands? {width : ℕ} (stamped : List StampedTouch) (clk pc opcode : ℕ)
    (rs1 rd : regidx) (immediate : BitVec width) : Option ITypeEvent :=
  match stamped with
  | [b, a] =>
      match b.touch.slot, a.touch.slot with
      | .opB, .opA =>
          some
            { clk := clk
              pc := pc
              opcode := opcode
              opA := (regidxBits rd).toNat
              opB := (regidxBits rs1).toNat
              imm := sextNat immediate
              b := b.touch.pulled.toNat
              prevA := a.touch.pulled.toNat
              prevTsA := a.previous
              prevTsB := b.previous }
      | _, _ => none
  | _ => none

/-- Build the shared I-type record in its ADDI, JALR, or immutable branch interpretation. -/
@[expose] def iTypeEvent? (decoded : instruction) (stamped : List StampedTouch)
    (clk pc opcode : ℕ) : Option ITypeEvent :=
  match decoded with
  | .ITYPE (imm, rs1, rd, _) => iOperands? stamped clk pc opcode rs1 rd imm
  | .JALR (imm, rs1, rd) => iOperands? stamped clk pc opcode rs1 rd imm
  | .BTYPE (imm, rs2, rs1, _) => iOperands? stamped clk pc opcode rs2 rs1 imm
  | _ => none

/-- Build the one-register J/U adapter shape. -/
@[expose] def jTypeEvent? (decoded : instruction) (stamped : List StampedTouch)
    (clk pc opcode : ℕ) : Option JTypeEvent :=
  match stamped with
  | [a] =>
      match a.touch.slot with
      | .opA =>
          match decoded with
          | .UTYPE (imm, rd, _) =>
              let value := utypeImmediateNat imm
              some
                { clk := clk
                  pc := pc
                  opcode := opcode
                  opA := (regidxBits rd).toNat
                  immB := value
                  immC := value
                  prevA := a.touch.pulled.toNat
                  prevTsA := a.previous }
          | .JAL (imm, rd) =>
              some
                { clk := clk
                  pc := pc
                  opcode := opcode
                  opA := (regidxBits rd).toNat
                  immB := (imm.signExtend 64).toNat
                  immC := 0
                  prevA := a.touch.pulled.toNat
                  prevTsA := a.previous }
          | _ => none
      | _ => none
  | _ => none

/-- The common RAM/B/A adapter fields for loads and stores. -/
@[expose] def memoryOperands (ram b a : StampedTouch) (clk pc opcode : ℕ)
    (imm : BitVec 12) (rs1 opA : regidx) : MemoryEvent where
  clk := clk
  pc := pc
  opcode := opcode
  opA := (regidxBits opA).toNat
  opB := (regidxBits rs1).toNat
  imm := sextNat imm
  b := b.touch.pulled.toNat
  prevA := a.touch.pulled.toNat
  prevTsA := a.previous
  prevTsB := b.previous
  prevMem := ram.touch.pulled.toNat
  prevTsMem := ram.previous

/-- Build the RAM/B/A memory-family record. -/
@[expose] def memoryEvent? (decoded : instruction) (stamped : List StampedTouch)
    (clk pc opcode : ℕ) : Option MemoryEvent :=
  match stamped with
  | [ram, b, a] =>
      match ram.touch.slot, b.touch.slot, a.touch.slot with
      | .ram, .opB, .opA =>
          match decoded with
          | .LOAD (imm, rs1, rd, _, _) => some (memoryOperands ram b a clk pc opcode imm rs1 rd)
          | .STORE (imm, rs2, rs1, _) => some (memoryOperands ram b a clk pc opcode imm rs1 rs2)
          | _ => none
      | _, _, _ => none
  | _ => none

/-! ## Registry-indexed compilation -/

/-- Select the event constructor for a registry identity. The transition compiler determines
the identity with `instructionRouteId` before calling this function. -/
@[expose] def instructionEventFor? (id : InstructionChipId) (decoded : instruction)
    (stamped : List StampedTouch) (clk pc opcode : ℕ) : Option id.Event :=
  match id with
  | .add => rTypeEvent? decoded stamped clk pc opcode
  | .addi => iTypeEvent? decoded stamped clk pc opcode
  | .addw => aluTypeEvent? decoded stamped clk pc opcode
  | .sub => rTypeEvent? decoded stamped clk pc opcode
  | .subw => rTypeEvent? decoded stamped clk pc opcode
  | .bitwise => aluTypeEvent? decoded stamped clk pc opcode
  | .lt => aluTypeEvent? decoded stamped clk pc opcode
  | .shiftLeft => aluTypeEvent? decoded stamped clk pc opcode
  | .shiftRight => aluTypeEvent? decoded stamped clk pc opcode
  | .jal => jTypeEvent? decoded stamped clk pc opcode
  | .jalr => iTypeEvent? decoded stamped clk pc opcode
  | .branch => iTypeEvent? decoded stamped clk pc opcode
  | .uType => jTypeEvent? decoded stamped clk pc opcode
  | .loadByte => memoryEvent? decoded stamped clk pc opcode
  | .loadHalf => memoryEvent? decoded stamped clk pc opcode
  | .loadWord => memoryEvent? decoded stamped clk pc opcode
  | .loadDouble => memoryEvent? decoded stamped clk pc opcode
  | .loadX0 => memoryEvent? decoded stamped clk pc opcode
  | .storeByte => memoryEvent? decoded stamped clk pc opcode
  | .storeHalf => memoryEvent? decoded stamped clk pc opcode
  | .storeWord => memoryEvent? decoded stamped clk pc opcode
  | .storeDouble => memoryEvent? decoded stamped clk pc opcode
  | .mul => rTypeEvent? decoded stamped clk pc opcode
  | .divRem => rTypeEvent? decoded stamped clk pc opcode
  | .aluX0 => aluTypeEvent? decoded stamped clk pc opcode

end SP1Clean.TraceGen.InstructionEvent
