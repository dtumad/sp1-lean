/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Semantics.ISA.ProgramCounter
public import SP1Clean.Semantics.ISA.InstructionRouting
public import SP1Clean.Machine.Ledger.ProgramChip
public import SP1Clean.Semantics.Sail.GuestProgram
public import SP1Clean.Semantics.Sail.SailDecode
public import SP1Clean.Math.WordEncoding

/-! # The committed Program row and the decoder image

`instrToProgramRow` projects a Sail instruction to the values committed on the
Program bus. The guarded projection restricts the instruction to the canonical
decoder image. A `decodedInROM` witness also fixes the fetched word and the result
of Sail's `ext_decode` in every configured state. ECALL has a separate committed
row. Family-specific inversions live in `Decode` and `MemoryDecode`.
-/

@[expose] public section

open LeanRV64D
namespace SP1Clean.Semantics

open Sail LeanRV64D LeanRV64D.Functions
open SP1Clean.ProgramChip (ProgramRow)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-! ## Instruction projection -/

/-- A register index as the field element committed on the Program bus (its 5-bit value,
`0..31`). -/
def regidxVal (r : regidx) : ZMod p := match r with | .Regidx b => (b.toNat : ZMod p)

/-- **Every committed register index is `< 32`.** A `regidx` is a `BitVec 5`, so its committed
`regidxVal` is a field element whose `.val` is the 5-bit register number — necessarily `< 32`. This
is the *decode-intrinsic* source-register bound (`op_b`/`op_c < 32`): SP1 does **not** range-check
the source indices in-circuit (the Program bus's `ProgramMsg.RowSpec` bounds only the write index
`op_a`), so this is the honest — and only — provenance of the bound, derived from the 5-bit
instruction encoding rather than assumed on the boundary. -/
theorem regidxVal_val_lt (r : regidx) : (regidxVal (p := p) r).val < 32 := by
  obtain ⟨b⟩ := r
  have hb : b.toNat < 32 := Nat.lt_of_lt_of_le b.isLt (by decide)
  have hp : b.toNat < p := by have := Fact.out (p := 2 ^ 17 < p); omega
  rwa [regidxVal, ZMod.val_natCast_of_lt hp]

/-- LeanRV64D R-type op → SP1 `Opcode` (the committed `opcode` discriminant via `Opcode.toNat`). The
32-bit-word arms (`ADDW`…) are a distinct AST constructor (`RTYPEW`/`ropw`), handled separately. -/
def ropToOpcode : rop → Opcode
  | .ADD => .ADD | .SUB => .SUB | .SLL => .SLL | .SLT => .SLT | .SLTU => .SLTU
  | .XOR => .XOR | .SRL => .SRL | .SRA => .SRA | .OR => .OR | .AND => .AND

/-- LeanRV64D I-type op → SP1 `Opcode`. Only `ADDI` is its own opcode; the rest commit their R-type
opcode distinguished by `imm_c = 1` (SP1's `disassembler/rrs.rs`: `XORI → XOR`, `ORI → OR`,
`ANDI → AND`, `SLTI → SLT`, `SLTIU → SLTU`). -/
def iopToOpcode : iop → Opcode
  | .ADDI => .ADDI | .SLTI => .SLT | .SLTIU => .SLTU
  | .XORI => .XOR | .ORI => .OR | .ANDI => .AND

/-- U-type op → SP1 `Opcode` (`LUI`/`AUIPC` are their own opcodes). -/
def uopToOpcode : uop → Opcode | .LUI => .LUI | .AUIPC => .AUIPC

/-- Branch op → SP1 `Opcode`. -/
def bopToOpcode : bop → Opcode
  | .BEQ => .BEQ | .BNE => .BNE | .BLT => .BLT | .BGE => .BGE | .BLTU => .BLTU | .BGEU => .BGEU

/-- Load op → SP1 `Opcode`, keyed on byte-width (`word_width` is the byte count `1/2/4/8`) and the
unsigned flag (`disassembler/rrs.rs`: `LB/LBU/LH/LHU/LW/LWU/LD`). -/
def loadOpcode (width : word_width) (isU : Bool) : Opcode :=
  if width == 1 then (if isU then .LBU else .LB)
  else if width == 2 then (if isU then .LHU else .LH)
  else if width == 4 then (if isU then .LWU else .LW)
  else .LD

/-- Store op → SP1 `Opcode`, keyed on byte-width (`SB/SH/SW/SD`). -/
def storeOpcode (width : word_width) : Opcode :=
  if width == 1 then .SB else if width == 2 then .SH else if width == 4 then .SW else .SD

/-- Shift-immediate op → SP1 `Opcode` (shifts share the R-type shift opcode, `imm_c = 1`). -/
def sopToOpcode : sop → Opcode | .SLLI => .SLL | .SRLI => .SRL | .SRAI => .SRA

/-- Word shift-immediate op → SP1 `Opcode`. -/
def sopwToOpcode : sopw → Opcode | .SLLIW => .SLLW | .SRLIW => .SRLW | .SRAIW => .SRAW

/-- RV64 word R-type op → SP1 `Opcode`. -/
def ropwToOpcode : ropw → Opcode
  | .ADDW => .ADDW | .SUBW => .SUBW | .SLLW => .SLLW | .SRLW => .SRLW | .SRAW => .SRAW

/-- M-extension multiply descriptor → SP1 `Opcode`: `result_part = Low` is `MUL`; the high-half
forms split on operand signedness (`MULH` signed×signed, `MULHU` unsigned×unsigned, `MULHSU`
signed×unsigned). The `High, Unsigned, Signed` combination is not a RISC-V instruction (defaulted,
unreachable in decode). -/
def mulOpToOpcode (m : mul_op) : Opcode :=
  match m.result_part, m.signed_rs1, m.signed_rs2 with
  | .Low, _, _ => .MUL
  | .High, .Signed, .Signed => .MULH
  | .High, .Unsigned, .Unsigned => .MULHU
  | .High, .Signed, .Unsigned => .MULHSU
  | .High, .Unsigned, .Signed => .MULHSU

/-- The proof-free dispatch information visible in a decoded Sail instruction: its SP1 opcode and
whether the register occupying the Program row's `op_a` slot is `x0`. -/
structure InstructionRouteKey where
  opcode : Opcode
  opAIsX0 : Bool
deriving DecidableEq, Repr

/-- Whether a Sail register index is `x0`, without passing through a field representation. -/
def regidxIsX0 : regidx → Bool
  | .Regidx index => decide (index = 0)

/-- Project every Sail instruction supported by `instrToProgramRow` to its pure dispatch key.
Unsupported instruction constructors return `none`; no field or projection proof is involved. -/
def instructionRouteKey : instruction → Option InstructionRouteKey
  | .RTYPE (_, _, rd, op) => some ⟨ropToOpcode op, regidxIsX0 rd⟩
  | .ITYPE (_, _, rd, op) => some ⟨iopToOpcode op, regidxIsX0 rd⟩
  | .UTYPE (_, rd, op) => some ⟨uopToOpcode op, regidxIsX0 rd⟩
  | .JAL (_, rd) => some ⟨.JAL, regidxIsX0 rd⟩
  | .JALR (_, _, rd) => some ⟨.JALR, regidxIsX0 rd⟩
  | .BTYPE (_, _, rs1, op) => some ⟨bopToOpcode op, regidxIsX0 rs1⟩
  | .LOAD (_, _, rd, isU, width) => some ⟨loadOpcode width isU, regidxIsX0 rd⟩
  | .STORE (_, rs2, _, width) => some ⟨storeOpcode width, regidxIsX0 rs2⟩
  | .SHIFTIOP (_, _, rd, op) => some ⟨sopToOpcode op, regidxIsX0 rd⟩
  | .SHIFTIWOP (_, _, rd, op) => some ⟨sopwToOpcode op, regidxIsX0 rd⟩
  | .ADDIW (_, _, rd) => some ⟨.ADDW, regidxIsX0 rd⟩
  | .RTYPEW (_, _, rd, op) => some ⟨ropwToOpcode op, regidxIsX0 rd⟩
  | .MUL (_, _, rd, op) => some ⟨mulOpToOpcode op, regidxIsX0 rd⟩
  | .MULW (_, _, rd) => some ⟨.MULW, regidxIsX0 rd⟩
  | .DIV (_, _, rd, isU) => some ⟨if isU then .DIVU else .DIV, regidxIsX0 rd⟩
  | .DIVW (_, _, rd, isU) => some ⟨if isU then .DIVUW else .DIVW, regidxIsX0 rd⟩
  | .REM (_, _, rd, isU) => some ⟨if isU then .REMU else .REM, regidxIsX0 rd⟩
  | .REMW (_, _, rd, isU) => some ⟨if isU then .REMUW else .REMW, regidxIsX0 rd⟩
  | _ => none

/-- Select the native instruction-table identity for a supported Sail instruction through the
canonical pure routing table. -/
def instructionRouteId (i : instruction) : Option SP1Clean.InstructionChipId :=
  (instructionRouteKey i).bind fun key => SP1Clean.routeId key.opcode key.opAIsX0

/-- Every key produced by the Sail-instruction projection is in the non-system opcode fragment.
This is the proof-free reason its canonical `routeId` lookup must succeed. -/
theorem instructionRouteKey_opcode_covered {i : instruction} {key : InstructionRouteKey}
    (keyEq : instructionRouteKey i = some key) :
    key.opcode ≠ Opcode.ECALL ∧ key.opcode ≠ Opcode.EBREAK ∧ key.opcode ≠ Opcode.UNIMP := by
  cases i <;> rename_i chunk <;> cases chunk <;> simp only [instructionRouteKey] at keyEq
  all_goals first | contradiction | (rw [Option.some.injEq] at keyEq; subst key)
  case UTYPE x =>
    rcases x with ⟨imm, rd, op⟩
    cases op <;> simp [uopToOpcode]
  case BTYPE x =>
    rcases x with ⟨imm, rs2, rs1, op⟩
    cases op <;> simp [bopToOpcode]
  case ITYPE x =>
    rcases x with ⟨imm, rs1, rd, op⟩
    cases op <;> simp [iopToOpcode]
  case SHIFTIOP x =>
    rcases x with ⟨shamt, rs1, rd, op⟩
    cases op <;> simp [sopToOpcode]
  case RTYPE x =>
    rcases x with ⟨rs2, rs1, rd, op⟩
    cases op <;> simp [ropToOpcode]
  case LOAD x =>
    rcases x with ⟨imm, rs1, rd, isU, width⟩
    by_cases h1 : width = 1 <;> by_cases h2 : width = 2 <;> by_cases h4 : width = 4 <;>
      cases isU <;> simp [loadOpcode, h1, h2, h4]
  case STORE x =>
    rcases x with ⟨imm, rs2, rs1, width⟩
    by_cases h1 : width = 1 <;> by_cases h2 : width = 2 <;> by_cases h4 : width = 4 <;>
      simp [storeOpcode, h1, h2, h4]
  case RTYPEW x =>
    rcases x with ⟨rs2, rs1, rd, op⟩
    cases op <;> simp [ropwToOpcode]
  case SHIFTIWOP x =>
    rcases x with ⟨shamt, rs1, rd, op⟩
    cases op <;> simp [sopwToOpcode]
  case MUL x =>
    rcases x with ⟨rs2, rs1, rd, op⟩
    rcases op with ⟨part, signed1, signed2⟩
    cases part <;> cases signed1 <;> cases signed2 <;> simp [mulOpToOpcode]
  case DIV x | REM x | DIVW x | REMW x =>
    rcases x with ⟨rs2, rs1, rd, isU⟩
    cases isU <;> simp
  all_goals simp

/-- Project a decoded LeanRV64D `instruction` (at a given pc) to the committed Program-bus row.
R-type: `RTYPE (rs2, rs1, rd, op)` (the LeanRV64D tuple order, matching
`AddSail.spec_add`/`execute_RTYPE`) maps to `op_a := rd`, `op_b := #v[rs1,0,0,0]`, `op_c :=
#v[rs2,0,0,0]`, `imm_b = imm_c = 0`, `op_a_0 := (rd == x0)`; the other supported instruction
families follow the same shape, arm by arm below. Unsupported instruction families are `none`. -/
def instrToProgramRow (pc : Vector (ZMod p) 3) : instruction → Option (ProgramRow (ZMod p))
  | .RTYPE (rs2, rs1, rd, op) =>
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((ropToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .ITYPE (imm, rs1, rd, op) =>
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((iopToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .UTYPE (imm, rd, op) =>
      -- LUI/AUIPC: op_b = op_c = sign-extended (imm << 12); both immediates.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((uopToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := Word.ofBitVec64 ((imm.signExtend 64) <<< 12),
             imm_b := 1,
             op_c := Word.ofBitVec64 ((imm.signExtend 64) <<< 12),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .JAL (imm, rd) =>
      -- JAL: op_a = rd, op_b = sign-extended jump offset (immediate), op_c = 0.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((Opcode.JAL).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := Word.ofBitVec64 (imm.signExtend 64),
             imm_b := 1,
             op_c := #v[0, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .JALR (imm, rs1, rd) =>
      -- JALR: I-type-shaped — op_a = rd, op_b = rs1 (register), op_c = sign-extended immediate.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((Opcode.JALR).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .BTYPE (imm, rs2, rs1, op) =>
      -- Branches have no destination: op_a = rs1 (source), op_b = rs2 (source), op_c = offset.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((bopToOpcode op).toNat : ZMod p),
             op_a := regidxVal rs1,
             op_b := #v[regidxVal rs2, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rs1 = 0 then 1 else 0,
             imm_c := 1 }
  | .LOAD (imm, rs1, rd, isU, width) =>
      -- Loads: op_a = rd, op_b = rs1 (base register), op_c = sign-extended offset.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((loadOpcode width isU).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .STORE (imm, rs2, rs1, width) =>
      -- Stores have no destination: op_a = rs2 (value source), op_b = rs1 (base), op_c = offset.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((storeOpcode width).toNat : ZMod p),
             op_a := regidxVal rs2,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rs2 = 0 then 1 else 0,
             imm_c := 1 }
  | .SHIFTIOP (shamt, rs1, rd, op) =>
      -- SLLI/SRLI/SRAI: I-type shape, op_c = zero-extended shift amount.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((sopToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (shamt.setWidth 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .SHIFTIWOP (shamt, rs1, rd, op) =>
      -- SLLIW/SRLIW/SRAIW: I-type shape, op_c = zero-extended (5-bit) shift amount.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((sopwToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (shamt.setWidth 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .ADDIW (imm, rs1, rd) =>
      -- ADDIW: no own opcode — commits ADDW with imm_c = 1 (I-type shape).
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((Opcode.ADDW).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 }
  | .RTYPEW (rs2, rs1, rd, op) =>
      -- ADDW/SUBW/SLLW/SRLW/SRAW: R-type shape.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((ropwToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .MUL (rs2, rs1, rd, m) =>
      -- MUL/MULH/MULHU/MULHSU: R-type shape, opcode from the multiply descriptor.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((mulOpToOpcode m).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .MULW (rs2, rs1, rd) =>
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((Opcode.MULW).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .DIV (rs2, rs1, rd, isU) =>
      -- DIV/DIVU: R-type shape, opcode by signedness.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := (((if isU then Opcode.DIVU else Opcode.DIV)).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .DIVW (rs2, rs1, rd, isU) =>
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := (((if isU then Opcode.DIVUW else Opcode.DIVW)).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .REM (rs2, rs1, rd, isU) =>
      -- REM/REMU: R-type shape, opcode by signedness.
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := (((if isU then Opcode.REMU else Opcode.REM)).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | .REMW (rs2, rs1, rd, isU) =>
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := (((if isU then Opcode.REMUW else Opcode.REMW)).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 }
  | _ => none

private theorem regidxVal_eq_zero_iff_regidxIsX0 (r : regidx) :
    regidxVal (p := p) r = 0 ↔ regidxIsX0 r = true := by
  obtain ⟨index⟩ := r
  simp only [regidxVal, regidxIsX0, decide_eq_true_eq]
  constructor
  · intro castEq
    apply BitVec.eq_of_toNat_eq
    have hp : 2 ^ 17 < p := Fact.out
    have indexLt : index.toNat < 32 := by simpa using index.isLt
    have valEq := congrArg ZMod.val castEq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at valEq
    simpa using valEq
  · rintro rfl
    simp

private theorem regidxRouteFlag_eq (r : regidx) :
    (if regidxVal (p := p) r = 0 then (1 : ZMod p) else 0) =
      if regidxIsX0 r then 1 else 0 := by
  by_cases fieldZero : regidxVal (p := p) r = 0
  · have pureZero := (regidxVal_eq_zero_iff_regidxIsX0 (p := p) r).mp fieldZero
    simp [fieldZero, pureZero]
  · cases pureZero : regidxIsX0 r with
    | false => simp [fieldZero]
    | true => exact (fieldZero ((regidxVal_eq_zero_iff_regidxIsX0 (p := p) r).mpr pureZero)).elim

/-- A successful Program-row projection agrees with the proof-free routing projection: the key
exists, its opcode and `op_a == x0` bit are exactly the committed columns, and its selected chip is
obtained from the canonical `routeId` table. -/
theorem instrToProgramRow_route_agreement {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (projection : instrToProgramRow pc i = some row) :
    ∃ key,
      instructionRouteKey i = some key ∧
      row.opcode = (key.opcode.toNat : ZMod p) ∧
      row.op_a_0 = (if key.opAIsX0 then 1 else 0) ∧
      instructionRouteId i = SP1Clean.routeId key.opcode key.opAIsX0 := by
  cases i <;> rename_i chunk <;> cases chunk <;> simp only [instrToProgramRow] at projection
  all_goals first | contradiction | (rw [Option.some.injEq] at projection; subst row)
  all_goals
    refine ⟨_, rfl, rfl, ?_, rfl⟩
    exact regidxRouteFlag_eq _

/-- A successful Program-row projection retains both levels of canonical routing evidence: the
proof-free instruction key and the selected identity in the 25-table registry. -/
theorem instrToProgramRow_route_exists {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (projection : instrToProgramRow pc i = some row) :
    ∃ key chipId,
      instructionRouteKey i = some key ∧ instructionRouteId i = some chipId := by
  obtain ⟨key, keyEq, -, -, -⟩ := instrToProgramRow_route_agreement projection
  obtain ⟨chipId, routeEq⟩ :=
    SP1Clean.routeId_exists (instructionRouteKey_opcode_covered keyEq)
  refine ⟨key, chipId, keyEq, ?_⟩
  simp only [instructionRouteId, keyEq, Option.bind_some]
  exact routeEq

omit [Fact (2 ^ 17 < p)] in
/-- Every successfully decoded Program row carries the canonical `op_a_0` indicator.  This is the
decode-side half of SP1's `rd == x0` routing discipline; individual chip constraints pin the flag to
the branch of the dispatcher they implement. -/
theorem instrToProgramRow_op_a_0 {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (h : instrToProgramRow pc i = some row) :
    row.op_a_0 = if row.op_a = 0 then 1 else 0 := by
  cases i <;> rename_i chunk <;> cases chunk <;> simp_all [instrToProgramRow] <;> rw [← h]

/-- Every register-shaped operand in a successfully projected instruction is a genuine five-bit
register index.  Immediate operands are deliberately excluded by their `imm_b`/`imm_c` gates: their
low limbs need not be below 32.  This is the family-independent decode fact required by Memory
grounding, and avoids re-inverting the instruction separately for every multi-opcode chip. -/
theorem instrToProgramRow_register_bounds {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (h : instrToProgramRow pc i = some row) :
    row.op_a.val < 32 ∧
      (row.imm_b = 0 → row.op_b[0].val < 32) ∧
      (row.imm_c = 0 → row.op_c[0].val < 32) := by
  cases i <;> rename_i chunk <;> cases chunk <;> simp only [instrToProgramRow] at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst row)
  all_goals simp [regidxVal_val_lt]

omit [Fact (2 ^ 17 < p)] in
/-- Every successfully projected instruction marks each operand as either a register (`0`) or an
immediate (`1`). This is decode provenance for conditional Memory traffic, not a trace-generator
assumption. -/
theorem instrToProgramRow_immediate_flags_binary {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (h : instrToProgramRow pc i = some row) :
    (row.imm_b = 0 ∨ row.imm_b = 1) ∧ (row.imm_c = 0 ∨ row.imm_c = 1) := by
  cases i <;> rename_i chunk <;> cases chunk <;> simp only [instrToProgramRow] at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst row)
  all_goals simp

/-- Immediate operands in a successfully projected instruction are canonical 64-bit words.  The
claim is conditional because register-shaped operand slots carry indices rather than values. -/
theorem instrToProgramRow_immediate_words_isU64 {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (h : instrToProgramRow pc i = some row) :
    (row.imm_b = 1 → Word.isU64 row.op_b) ∧
      (row.imm_c = 1 → Word.isU64 row.op_c) := by
  cases i <;> rename_i chunk <;> cases chunk <;> simp only [instrToProgramRow] at h
  all_goals first | contradiction | (rw [Option.some.injEq] at h; subst row)
  all_goals simp [Word.isU64_ofBitVec64]
  all_goals simp [Word.isU64]
  all_goals intro i; fin_cases i <;> rename_i chunk <;> cases chunk <;> norm_num

omit [Fact (2 ^ 17 < p)] in
/-- An R-type row has three register indices. Its immediate flags and the high limbs
of both source operands are zero. -/
theorem instrToProgramRow_rtype (pc : Vector (ZMod p) 3) (rs2 rs1 rd : regidx) (op : rop) :
    instrToProgramRow pc (.RTYPE (rs2, rs1, rd, op)) =
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((ropToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := #v[regidxVal rs2, 0, 0, 0],
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 0 } := rfl

omit [Fact (2 ^ 17 < p)] in
/-- The I-type projection, unfolded — `op_a = rd`, `op_b[0] = rs1`, `op_c = sign-extended
immediate` (as little-endian limbs), `imm_c = 1`, opcode the SP1 discriminant (`ADDI` its own; the
rest the R-type opcode, per `iopToOpcode`). -/
theorem instrToProgramRow_itype (pc : Vector (ZMod p) 3) (imm : BitVec 12) (rs1 rd : regidx)
    (op : iop) :
    instrToProgramRow pc (.ITYPE (imm, rs1, rd, op)) =
      some { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
             opcode := ((iopToOpcode op).toNat : ZMod p),
             op_a := regidxVal rd,
             op_b := #v[regidxVal rs1, 0, 0, 0],
             imm_b := 0,
             op_c := Word.ofBitVec64 (imm.signExtend 64),
             op_a_0 := if regidxVal (p := p) rd = 0 then 1 else 0,
             imm_c := 1 } := rfl

/-! ## Opcode and register reflection -/

/-- Every SP1 opcode discriminant is `< 53` — so it casts injectively into `ZMod p` (`2^17 < p`). -/
theorem opcode_toNat_lt (o : Opcode) : o.toNat < 53 := by cases o <;> decide

/-- **Opcode cast reflection (generic).** In `ZMod p` (`2^17 < p`), two opcode discriminants
equal as field elements are equal in `ℕ` — the injectivity of `Nat.cast` on the opcode range (`<
53`) the whole decode-inversion family rides. -/
theorem opcodeCast_inj {o o' : Opcode} (h : (o.toNat : ZMod p) = (o'.toNat : ZMod p)) :
    o.toNat = o'.toNat := by
  have hp : (2:ℕ) ^ 17 < p := Fact.out
  have h1 := opcode_toNat_lt o
  have h1' := opcode_toNat_lt o'
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2

/-- `ECALL` is the unique opcode with its discriminant (`50`). -/
theorem opcode_eq_ecall_of_toNat (a : Opcode) (h : a.toNat = Opcode.ECALL.toNat) :
    a = Opcode.ECALL := by
  revert h; cases a <;> decide

/-- **`regidxVal` is injective on the register-index range.** Two 5-bit register indices with
equal committed field values (`(·.toNat : ZMod p)`) are equal — the indices are `< 32 < 2^17 < p`,
so `Nat.cast` does not collide. The pinning fact the ∀-state decode uniqueness (`decodesRType`)
rides. -/
theorem regidx_bv_inj {x y : BitVec 5} (h : (x.toNat : ZMod p) = (y.toNat : ZMod p)) : x = y := by
  have hp : (2 : ℕ) ^ 17 < p := Fact.out
  have hxy : x.toNat = y.toNat := by
    have hh := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by have := x.isLt; omega),
      ZMod.val_natCast_of_lt (by have := y.isLt; omega)] at hh
  exact BitVec.eq_of_toNat_eq hxy

/-- The pc-limb vector of a program row. -/
def rowPcVec (row : ProgramRow (ZMod p)) : Vector (ZMod p) 3 := #v[row.pc0, row.pc1, row.pc2]

/-- The 64-bit pc a program row's limbs reassemble to (the `fetchWord` key). -/
def pcBitsOfRow (row : ProgramRow (ZMod p)) : BitVec 64 :=
  pcBitsOfVals row.pc0.val row.pc1.val row.pc2.val

/-! ## Canonical multiply and memory operands -/

/-- The 4 canonical `mul_op` records — exactly the image of `encdec_mul_op_backwards`:
(Low,S,S) = MUL, (High,S,S) = MULH, (High,S,U) = MULHSU, (High,U,U) = MULHU. The 4 others (incl.
(High,U,S), the phantom MULHSU alias with a different product) are never decoded. -/
def mulOpCanonical (m : mul_op) : Bool :=
  match m.result_part, m.signed_rs1, m.signed_rs2 with
  | .Low, .Signed, .Signed => true
  | .High, .Signed, .Signed => true
  | .High, .Signed, .Unsigned => true
  | .High, .Unsigned, .Unsigned => true
  | _, _, _ => false

/-- The LOAD widths the decoder can emit (`valid_load_encdec`, RV64 `xlen_bytes = 8`):
width ∈ {1,2,4} any sign, width 8 only signed (no LDU). -/
def loadWidthOK (width : word_width) (isU : Bool) : Bool :=
  width == 1 || width == 2 || width == 4 || (width == 8 && !isU)

/-- The STORE widths the decoder can emit (`width_enc_backwards` image): {1,2,4,8}. -/
def storeWidthOK (width : word_width) : Bool :=
  width == 1 || width == 2 || width == 4 || width == 8

/-- The guarded image of the pinned decoder. Most Sail instruction constructors are already
exactly the image accepted by SP1. Multiply descriptors and load/store widths have a slightly
wider generated carrier, so these three families retain their explicit fail-closed guards here,
beside the canonical decode and routing projections that consume them. -/
def instructionImageOK : instruction → Bool
  | .MUL (_, _, _, operation) => mulOpCanonical operation
  | .LOAD (_, _, _, isUnsigned, width) => loadWidthOK width isUnsigned
  | .STORE (_, _, _, width) => storeWidthOK width
  | _ => true

/-- `instrToProgramRow` with the MUL/LOAD/STORE arms image-guarded (a guard wrapper, definitionally
equal to inlining the guards into the three arms). -/
def instrToProgramRow' (pc : Vector (ZMod p) 3) : instruction → Option (ProgramRow (ZMod p))
  | .MUL (rs2, rs1, rd, m) =>
      if mulOpCanonical m then instrToProgramRow pc (.MUL (rs2, rs1, rd, m)) else none
  | .LOAD (imm, rs1, rd, isU, width) =>
      if loadWidthOK width isU then
        instrToProgramRow pc (.LOAD (imm, rs1, rd, isU, width)) else none
  | .STORE (imm, rs2, rs1, width) =>
      if storeWidthOK width then instrToProgramRow pc (.STORE (imm, rs2, rs1, width)) else none
  | i => instrToProgramRow pc i

omit [Fact (2 ^ 17 < p)] in
/-- The guards only restrict: a primed projection is an unprimed one. -/
theorem instrToProgramRow'_some {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow' pc i = some row) : instrToProgramRow pc i = some row := by
  unfold instrToProgramRow' at h
  split at h <;>
    first
      | exact h
      | (split at h <;> first | exact h | exact absurd h (by simp))

/-- The guarded decoder projection has the same pure routing agreement as its unguarded source. -/
theorem instrToProgramRow'_route_agreement {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (projection : instrToProgramRow' pc i = some row) :
    ∃ key,
      instructionRouteKey i = some key ∧
      row.opcode = (key.opcode.toNat : ZMod p) ∧
      row.op_a_0 = (if key.opAIsX0 then 1 else 0) ∧
      instructionRouteId i = SP1Clean.routeId key.opcode key.opAIsX0 :=
  instrToProgramRow_route_agreement (instrToProgramRow'_some projection)

/-- Guarded Program projections retain the same key and selected route identity. -/
theorem instrToProgramRow'_route_exists {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (projection : instrToProgramRow' pc i = some row) :
    ∃ key chipId,
      instructionRouteKey i = some key ∧ instructionRouteId i = some chipId :=
  instrToProgramRow_route_exists (instrToProgramRow'_some projection)

omit [Fact (2 ^ 17 < p)] in
/-- Guard extraction at the MUL arm: a primed projection of a `.MUL` forces canonicity. -/
theorem instrToProgramRow'_mul_canonical {pc : Vector (ZMod p) 3} {rs2 rs1 rd : regidx}
    {m : mul_op} {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow' pc (.MUL (rs2, rs1, rd, m)) = some row) :
    mulOpCanonical m = true := by
  cases hcm : mulOpCanonical m with
  | true => rfl
  | false =>
    rw [instrToProgramRow', hcm] at h
    simp at h

omit [Fact (2 ^ 17 < p)] in
/-- On concrete constructors the primed projection is unguarded (default arm). -/
theorem instrToProgramRow'_rtype (pc : Vector (ZMod p) 3) (t : regidx × regidx × regidx × rop) :
    instrToProgramRow' pc (.RTYPE t) = instrToProgramRow pc (.RTYPE t) := rfl

omit [Fact (2 ^ 17 < p)] in
/-- Guard extraction at the LOAD arm: a primed projection of a `.LOAD` forces width validity
(the `loadWidthOK` image the guard buys). The `instrToProgramRow'_mul_canonical` twin for LOAD. -/
theorem instrToProgramRow'_load_valid {pc : Vector (ZMod p) 3}
    {imm : BitVec 12} {rs1 rd : regidx} {isU : Bool} {width : word_width}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow' pc (.LOAD (imm, rs1, rd, isU, width)) = some row) :
    loadWidthOK width isU = true := by
  cases hcm : loadWidthOK width isU with
  | true => rfl
  | false =>
    rw [instrToProgramRow', hcm] at h
    simp at h

omit [Fact (2 ^ 17 < p)] in
/-- A guarded store projection forces its byte width to be valid. -/
theorem instrToProgramRow'_store_valid {pc : Vector (ZMod p) 3}
    {imm : BitVec 12} {rs2 rs1 : regidx} {width : word_width}
    {row : ProgramRow (ZMod p)}
    (h : instrToProgramRow' pc (.STORE (imm, rs2, rs1, width)) = some row) :
    storeWidthOK width = true := by
  cases hcm : storeWidthOK width with
  | true => rfl
  | false =>
    rw [instrToProgramRow', hcm] at h
    simp at h

omit [Fact (2 ^ 17 < p)] in
/-- Any successful guarded Program projection lies in the single decoder image accepted by the
shared transition view. This packages the three exceptional guards without exposing them to
soundness or completeness consumers. -/
theorem instructionImageOK_of_instrToProgramRow'_some
    {pc : Vector (ZMod p) 3} {i : instruction} {row : ProgramRow (ZMod p)}
    (projected : instrToProgramRow' pc i = some row) :
    instructionImageOK i = true := by
  cases i <;> rename_i chunk <;> cases chunk
  case MUL tuple =>
      rcases tuple with ⟨rs2, rs1, rd, operation⟩
      exact instrToProgramRow'_mul_canonical projected
  case LOAD tuple =>
      rcases tuple with ⟨immediate, rs1, rd, isUnsigned, width⟩
      exact instrToProgramRow'_load_valid projected
  case STORE tuple =>
      rcases tuple with ⟨immediate, rs2, rs1, width⟩
      exact instrToProgramRow'_store_valid projected
  all_goals rfl

/-- The ROM supplies one word and one decoded instruction for every configured state.
Its guarded projection must equal the committed row. The guard excludes noncanonical
multiply records and invalid access widths even when they share a valid opcode. -/
def decodedInROM (prog : GuestProgram) (row : ProgramRow (ZMod p)) : Prop :=
  ∃ (w : BitVec 32) (I : instruction),
    prog.fetchWord (pcBitsOfRow row) = some w ∧
    ConfiguredDecode w I ∧
    instrToProgramRow' (rowPcVec row) I = some row

omit [Fact (2 ^ 17 < p)] in
/-- Read the fetched word, Sail decode result and raw projection at one configured state. -/
theorem decodedInROM.decodes {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) (s : SailState) (hs : SailConfigured s) :
    ∃ w i, prog.fetchWord (pcBitsOfRow row) = some w ∧
      (runSail (ext_decode w)) s = .ok i s ∧ instrToProgramRow (rowPcVec row) i = some row := by
  obtain ⟨w, I, hfetch, hrun, hrow⟩ := h
  exact ⟨w, I, hfetch, hrun s hs, instrToProgramRow'_some hrow⟩

/-! ## Committed program rows

`instrToProgramRow`/`instrToProgramRow'` are deliberately the **instruction-chip** projection:
their image is the routed 25-chip fragment (`instrToProgramRow_route_agreement`), and the whole
decode-inversion family plus the grounding walk ride that. The halting shard's `ECALL` site is
committed in ROM too, but it routes to the **halt system table**, not an instruction chip — so the
committed-row vocabulary extends `decodedInROM` with an explicit encoding-pinned `ECALL` branch
rather than widening the projection (which would falsify the routing lemmas). SP1's transpiler
maps the fixed `ECALL` word `0x00000073` to operands `(x5, x10, x11)` with no immediates
(`../sp1 crates/core/executor/src/disassembler/rrs.rs: process_ecall`; `instruction.rs: encode`),
and the branch pins that literal word — the exact fetch fact `SP1Halted` consumes — so no
decoder-injectivity argument is ever needed. -/

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- The committed `ECALL` Program row at a pc: SP1's transpiled `ECALL` shape — opcode `ECALL`,
operands `(x5, x10, x11)` as register indices, no immediates, `op_a_0 = 0` (`x5 ≠ x0`). Matches
the halt table's Program pull (`Native/Chips/HaltChip/Defs.lean`, `programMsg`)
field-for-field. -/
def ecallProgramRow (pc : Vector (ZMod p) 3) : ProgramRow (ZMod p) :=
  { pc0 := pc[0], pc1 := pc[1], pc2 := pc[2],
    opcode := ((Opcode.ECALL).toNat : ZMod p),
    op_a := 5, op_b := #v[10, 0, 0, 0], imm_b := 0,
    op_c := #v[11, 0, 0, 0], op_a_0 := 0, imm_c := 0 }

/-- The program table accepts a guarded instruction row or the fixed row produced
by transpiling the literal ECALL word. -/
def committedInROM (prog : GuestProgram) (row : ProgramRow (ZMod p)) : Prop :=
  decodedInROM prog row ∨
    (prog.fetchWord (pcBitsOfRow row) = some ECALL_ENC ∧ row = ecallProgramRow (rowPcVec row))

omit [Fact (2 ^ 17 < p)] in
/-- The instruction-chip fragment embeds. -/
theorem decodedInROM.committed {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) : committedInROM prog row := Or.inl h

omit [Fact (2 ^ 17 < p)] in
/-- The `ECALL`-site introduction: the ROM word and the transpiled row shape. -/
theorem committedInROM_ecall {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (hfetch : prog.fetchWord (pcBitsOfRow row) = some ECALL_ENC)
    (hrow : row = ecallProgramRow (rowPcVec row)) : committedInROM prog row :=
  Or.inr ⟨hfetch, hrow⟩

/-- Every projected instruction-chip row's opcode is a covered (non-`ECALL`) discriminant — via
the routing agreement and the proof-free coverage of `instructionRouteKey`. -/
theorem instrToProgramRow'_opcode_ne_ecall {pc : Vector (ZMod p) 3} {i : instruction}
    {row : ProgramRow (ZMod p)} (h : instrToProgramRow' pc i = some row) :
    row.opcode ≠ ((Opcode.ECALL).toNat : ZMod p) := by
  obtain ⟨key, keyEq, hop, -, -⟩ := instrToProgramRow'_route_agreement h
  obtain ⟨hne, -, -⟩ := instructionRouteKey_opcode_covered keyEq
  intro hEq
  exact hne (opcode_eq_ecall_of_toNat _ (opcodeCast_inj (hop.symm.trans hEq)))

/-- `decodedInROM` rows never carry the `ECALL` discriminant. -/
theorem decodedInROM_opcode_ne_ecall {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) : row.opcode ≠ ((Opcode.ECALL).toNat : ZMod p) := by
  obtain ⟨w, I, -, -, hrow⟩ := h
  exact instrToProgramRow'_opcode_ne_ecall hrow

omit [Fact (2 ^ 17 < p)] in
/-- A non-ECALL opcode selects the instruction branch of program membership. -/
theorem committedInROM.decoded_of_opcode_ne {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : committedInROM prog row) (hne : row.opcode ≠ ((Opcode.ECALL).toNat : ZMod p)) :
    decodedInROM prog row := by
  rcases h with h | ⟨-, hrow⟩
  · exact h
  · exact absurd (by rw [hrow]; rfl) hne

/-- The halt-side eliminator: a committed row whose opcode **is** `ECALL`'s is the literal
transpiled `ECALL` site — the ROM holds `ECALL_ENC` at its pc (the fetch fact `SP1Halted`
consumes) and the operand columns are pinned to `(x5, x10, x11)`. -/
theorem committedInROM.ecall_of_opcode {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : committedInROM prog row) (hop : row.opcode = ((Opcode.ECALL).toNat : ZMod p)) :
    prog.fetchWord (pcBitsOfRow row) = some ECALL_ENC ∧ row = ecallProgramRow (rowPcVec row) := by
  rcases h with h | h
  · exact absurd hop (decodedInROM_opcode_ne_ecall h)
  · exact h

omit [Fact (2 ^ 17 < p)] in
/-- The official Sail instruction families routed by SP1's `AluX0` chip. Immediate ALU and shift
forms are included explicitly: SP1 reuses the corresponding register opcode and distinguishes them
with `imm_c`. -/
def IsCoreAluInstruction : instruction → Prop
  | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .ADDIW _ | .RTYPEW _ | .SHIFTIWOP _
  | .MUL _ | .DIV _ | .REM _ | .MULW _ | .DIVW _ | .REMW _ => True
  | _ => False

/-- A projected Program row whose SP1 opcode lies in `0..28` comes from exactly one of the Sail
instruction families handled by `AluX0`. This is the semantic counterpart of Rust's `opcode < 29`
byte lookup; it avoids maintaining a second hand-written list of `(opcode, imm_c)` pairs in the chip
bridge. -/
theorem instrToProgramRow_isCoreAlu_of_opcode_lt
    {pc : Vector (ZMod p) 3} {i : instruction} {row : ProgramRow (ZMod p)}
    (projected : instrToProgramRow pc i = some row) (opcode_lt : row.opcode.val < 29) :
    IsCoreAluInstruction i := by
  have opcodeVal (opcode : Opcode) : ((opcode.toNat : ZMod p)).val = opcode.toNat :=
    ZMod.val_natCast_of_lt (lt_trans (opcode_toNat_lt opcode)
      (by have := Fact.out (p := 2 ^ 17 < p); omega))
  have notLt (opcode : Opcode) (outside : 29 ≤ opcode.toNat) :
      ¬ ((opcode.toNat : ZMod p)).val < 29 := by rw [opcodeVal]; omega
  have uopOutside (op : uop) : 29 ≤ (uopToOpcode op).toNat := by cases op <;> decide
  have bopOutside (op : bop) : 29 ≤ (bopToOpcode op).toNat := by cases op <;> decide
  have loadOutside (width : word_width) (isU : Bool) : 29 ≤ (loadOpcode width isU).toNat := by
    simp only [loadOpcode]; split_ifs <;> decide
  have storeOutside (width : word_width) : 29 ≤ (storeOpcode width).toNat := by
    simp only [storeOpcode]; split_ifs <;> decide
  simp only [instrToProgramRow] at projected
  split at projected
  all_goals first | contradiction | (rw [Option.some.injEq] at projected; subst row)
  all_goals simp only [IsCoreAluInstruction]
  all_goals first | (
    apply notLt _ ?_ opcode_lt
    first
    | exact uopOutside _
    | exact bopOutside _
    | exact loadOutside _ _
    | exact storeOutside _
    | decide)

/-- Program-specific ROM grounding inherits the family-independent register-index bounds of the
decoded instruction.  Consumers use the immediate gates to request bounds only for operands that
actually emit register Memory traffic. -/
theorem decodedInROM.register_bounds {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) :
    row.op_a.val < 32 ∧
      (row.imm_b = 0 → row.op_b[0].val < 32) ∧
      (row.imm_c = 0 → row.op_c[0].val < 32) := by
  obtain ⟨-, instruction, -, -, projected⟩ := h
  exact instrToProgramRow_register_bounds (instrToProgramRow'_some projected)

omit [Fact (2 ^ 17 < p)] in
/-- Program grounding inherits the two canonical immediate-selector bits of the decoded
instruction. -/
theorem decodedInROM.immediate_flags_binary {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) :
    (row.imm_b = 0 ∨ row.imm_b = 1) ∧ (row.imm_c = 0 ∨ row.imm_c = 1) := by
  obtain ⟨-, instruction, -, -, projected⟩ := h
  exact instrToProgramRow_immediate_flags_binary (instrToProgramRow'_some projected)

/-- Program-grounded immediate operands inherit the canonical `isU64` representation of the
official decode projection. -/
theorem decodedInROM.immediate_words_isU64 {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) :
    (row.imm_b = 1 → Word.isU64 row.op_b) ∧
      (row.imm_c = 1 → Word.isU64 row.op_c) := by
  obtain ⟨-, instruction, -, -, projected⟩ := h
  exact instrToProgramRow_immediate_words_isU64 (instrToProgramRow'_some projected)

omit [Fact (2 ^ 17 < p)] in
/-- Program grounding exposes the canonical `op_a_0` indicator without choosing an execution
state. -/
theorem decodedInROM.op_a_0_eq_indicator {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) :
    row.op_a_0 = if row.op_a = 0 then 1 else 0 := by
  obtain ⟨-, i, -, -, hrow⟩ := h
  exact instrToProgramRow_op_a_0 (instrToProgramRow'_some hrow)

omit [Fact (2 ^ 17 < p)] in
/-- A decoded row whose canonical zero-register flag is zero has a nonzero `op_a`. -/
theorem decodedInROM.op_a_ne_zero_of_op_a_0_eq_zero
    {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) (flagZero : row.op_a_0 = 0) : row.op_a ≠ 0 := by
  intro opAZero
  have indicator := h.op_a_0_eq_indicator
  rw [ite_eq_left opAZero, flagZero] at indicator
  exact zero_ne_one indicator

omit [Fact (2 ^ 17 < p)] in
/-- A decoded row whose canonical zero-register flag is one has `op_a = 0`. -/
theorem decodedInROM.op_a_eq_zero_of_op_a_0_eq_one
    {prog : GuestProgram} {row : ProgramRow (ZMod p)}
    (h : decodedInROM prog row) (flagOne : row.op_a_0 = 1) : row.op_a = 0 := by
  by_contra opANeZero
  have indicator := h.op_a_0_eq_indicator
  rw [ite_eq_right opANeZero, flagOne] at indicator
  exact one_ne_zero indicator

end SP1Clean.Semantics
