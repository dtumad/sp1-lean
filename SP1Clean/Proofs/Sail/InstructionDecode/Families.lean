module

import all SP1Clean.Proofs.Sail.InstructionDecode.Tactic
import SP1Clean.Semantics.Sail.SailDecode
public import SP1Clean.Semantics.ISA.InstructionDecode

/-! # Official Sail decoding of the supported integer encoding families

Every lemma leaves the instruction word, operand fields, and configured Sail state symbolic.
The whole-parser agreement theorem consumes these internal encoding cases; Program providers
and machine-theorem callers do not need to dispatch on them.
-/

public section

namespace SP1Clean.SailDecode.Symbolic

open LeanRV64D LeanRV64D.Functions Sail SP1Clean.Semantics
open SP1Clean.Semantics.InstructionDecode

/-- The low bit of funct3 selects unsigned division or remainder. -/
private theorem unsigned_field {word : BitVec 32} {f : BitVec 3}
    (funct : bits word 12 3 = f) : bits word 12 1 = BitVec.ofNat 1 f.toNat := by
  subst f
  apply BitVec.eq_of_toNat_eq
  simp only [InstructionDecode.bits, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The two low bits of funct3 select the memory width. The top bit encodes
zero extension for loads and is clear on all four stores. -/
private theorem memory_fields {word : BitVec 32} {f : BitVec 3}
    (funct : bits word 12 3 = f) :
    bits word 12 2 = BitVec.ofNat 2 f.toNat ∧
    bits word 14 1 = BitVec.ofNat 1 (f.toNat / 4) := by
  subst f
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [InstructionDecode.bits, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;> omega

theorem decode_ADD (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 0#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .ADD)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLL (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 1#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLL)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLT (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 2#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLT)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLTU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 3#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLTU)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_XOR (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 4#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .XOR)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRL (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRL)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_OR (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 6#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .OR)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_AND (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 7#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .AND)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SUB (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 0#3)
    (h2 : bits word 25 7 = 32#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SUB)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRA (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 32#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPE (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRA)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_ADDW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 0#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPEW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .ADDW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLLW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 1#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPEW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLLW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRLW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPEW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRLW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SUBW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 0#3)
    (h2 : bits word 25 7 = 32#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPEW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SUBW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRAW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 32#7) :
    (runSail (ext_decode word)) s = .ok (.RTYPEW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRAW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_MUL (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 0#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.MUL (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), ⟨.Low, .Signed, .Signed⟩)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_MULH (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 1#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.MUL (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), ⟨.High, .Signed, .Signed⟩)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_MULHSU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 2#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.MUL (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), ⟨.High, .Signed, .Unsigned⟩)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_MULHU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 3#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.MUL (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), ⟨.High, .Unsigned, .Unsigned⟩)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_DIV (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 4#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.DIV (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false)) s := by
  have hUnsigned : bits word 12 1 = 0#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_DIVU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.DIV (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true)) s := by
  have hUnsigned : bits word 12 1 = 1#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_REM (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 6#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.REM (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false)) s := by
  have hUnsigned : bits word 12 1 = 0#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_REMU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 51#7)
    (h1 : bits word 12 3 = 7#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.REM (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true)) s := by
  have hUnsigned : bits word 12 1 = 1#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_MULW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 0#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.MULW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5))) s := by
  sail_decode_walk s, cfg, hints

theorem decode_DIVW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 4#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.DIVW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false)) s := by
  have hUnsigned : bits word 12 1 = 0#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_DIVUW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.DIVW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true)) s := by
  have hUnsigned : bits word 12 1 = 1#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_REMW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 6#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.REMW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false)) s := by
  have hUnsigned : bits word 12 1 = 0#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_REMUW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 59#7)
    (h1 : bits word 12 3 = 7#3)
    (h2 : bits word 25 7 = 1#7) :
    (runSail (ext_decode word)) s = .ok (.REMW (.Regidx (bits word 20 5),
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true)) s := by
  have hUnsigned : bits word 12 1 = 1#1 := unsigned_field h1
  sail_decode_walk s, cfg, hints

theorem decode_ADDI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 0#3) :
    (runSail (ext_decode word)) s = .ok (.ITYPE (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .ADDI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLTI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 2#3) :
    (runSail (ext_decode word)) s = .ok (.ITYPE (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLTI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLTIU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 3#3) :
    (runSail (ext_decode word)) s = .ok (.ITYPE (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLTIU)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_XORI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 4#3) :
    (runSail (ext_decode word)) s = .ok (.ITYPE (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .XORI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_ORI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 6#3) :
    (runSail (ext_decode word)) s = .ok (.ITYPE (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .ORI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_ANDI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 7#3) :
    (runSail (ext_decode word)) s = .ok (.ITYPE (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .ANDI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_ADDIW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 27#7)
    (h1 : bits word 12 3 = 0#3) :
    (runSail (ext_decode word)) s = .ok (.ADDIW (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5))) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLLI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 1#3)
    (h2 : bits word 26 6 = 0#6) :
    (runSail (ext_decode word)) s = .ok (.SHIFTIOP (bits word 20 6,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLLI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRLI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 26 6 = 0#6) :
    (runSail (ext_decode word)) s = .ok (.SHIFTIOP (bits word 20 6,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRLI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRAI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 19#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 26 6 = 16#6) :
    (runSail (ext_decode word)) s = .ok (.SHIFTIOP (bits word 20 6,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRAI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SLLIW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 27#7)
    (h1 : bits word 12 3 = 1#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.SHIFTIWOP (bits word 20 5,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SLLIW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRLIW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 27#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 0#7) :
    (runSail (ext_decode word)) s = .ok (.SHIFTIWOP (bits word 20 5,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRLIW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_SRAIW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 27#7)
    (h1 : bits word 12 3 = 5#3)
    (h2 : bits word 25 7 = 32#7) :
    (runSail (ext_decode word)) s = .ok (.SHIFTIWOP (bits word 20 5,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), .SRAIW)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_LUI (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 55#7) :
    (runSail (ext_decode word)) s = .ok (.UTYPE (bits word 12 20,
      .Regidx (bits word 7 5), .LUI)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_AUIPC (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 23#7) :
    (runSail (ext_decode word)) s = .ok (.UTYPE (bits word 12 20,
      .Regidx (bits word 7 5), .AUIPC)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_JAL (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 111#7) :
    (runSail (ext_decode word)) s = .ok (.JAL (bits word 31 1 ++ bits word 12 8 ++ bits word 20 1 ++ bits word 21 10 ++ 0#1,
      .Regidx (bits word 7 5))) s := by
  sail_decode_walk s, cfg, hints

theorem decode_JALR (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 103#7)
    (h1 : bits word 12 3 = 0#3) :
    (runSail (ext_decode word)) s = .ok (.JALR (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5))) s := by
  sail_decode_walk s, cfg, hints

theorem decode_BEQ (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 99#7)
    (h1 : bits word 12 3 = 0#3) :
    (runSail (ext_decode word)) s = .ok (.BTYPE (bits word 31 1 ++ bits word 7 1 ++ bits word 25 6 ++ bits word 8 4 ++ 0#1,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), .BEQ)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_BNE (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 99#7)
    (h1 : bits word 12 3 = 1#3) :
    (runSail (ext_decode word)) s = .ok (.BTYPE (bits word 31 1 ++ bits word 7 1 ++ bits word 25 6 ++ bits word 8 4 ++ 0#1,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), .BNE)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_BLT (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 99#7)
    (h1 : bits word 12 3 = 4#3) :
    (runSail (ext_decode word)) s = .ok (.BTYPE (bits word 31 1 ++ bits word 7 1 ++ bits word 25 6 ++ bits word 8 4 ++ 0#1,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), .BLT)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_BGE (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 99#7)
    (h1 : bits word 12 3 = 5#3) :
    (runSail (ext_decode word)) s = .ok (.BTYPE (bits word 31 1 ++ bits word 7 1 ++ bits word 25 6 ++ bits word 8 4 ++ 0#1,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), .BGE)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_BLTU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 99#7)
    (h1 : bits word 12 3 = 6#3) :
    (runSail (ext_decode word)) s = .ok (.BTYPE (bits word 31 1 ++ bits word 7 1 ++ bits word 25 6 ++ bits word 8 4 ++ 0#1,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), .BLTU)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_BGEU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 99#7)
    (h1 : bits word 12 3 = 7#3) :
    (runSail (ext_decode word)) s = .ok (.BTYPE (bits word 31 1 ++ bits word 7 1 ++ bits word 25 6 ++ bits word 8 4 ++ 0#1,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), .BGEU)) s := by
  sail_decode_walk s, cfg, hints

theorem decode_LB (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 0#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false, 1)) s := by
  have hWidth : bits word 12 2 = 0#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_LH (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 1#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false, 2)) s := by
  have hWidth : bits word 12 2 = 1#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_LW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 2#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false, 4)) s := by
  have hWidth : bits word 12 2 = 2#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_LD (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 3#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), false, 8)) s := by
  have hWidth : bits word 12 2 = 3#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_LBU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 4#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true, 1)) s := by
  have hWidth : bits word 12 2 = 0#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 1#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_LHU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 5#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true, 2)) s := by
  have hWidth : bits word 12 2 = 1#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 1#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_LWU (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 3#7)
    (h1 : bits word 12 3 = 6#3) :
    (runSail (ext_decode word)) s = .ok (.LOAD (bits word 20 12,
      .Regidx (bits word 15 5),
      .Regidx (bits word 7 5), true, 4)) s := by
  have hWidth : bits word 12 2 = 2#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 1#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_SB (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 35#7)
    (h1 : bits word 12 3 = 0#3) :
    (runSail (ext_decode word)) s = .ok (.STORE (bits word 25 7 ++ bits word 7 5,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), 1)) s := by
  have hWidth : bits word 12 2 = 0#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_SH (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 35#7)
    (h1 : bits word 12 3 = 1#3) :
    (runSail (ext_decode word)) s = .ok (.STORE (bits word 25 7 ++ bits word 7 5,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), 2)) s := by
  have hWidth : bits word 12 2 = 1#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_SW (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 35#7)
    (h1 : bits word 12 3 = 2#3) :
    (runSail (ext_decode word)) s = .ok (.STORE (bits word 25 7 ++ bits word 7 5,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), 4)) s := by
  have hWidth : bits word 12 2 = 2#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

theorem decode_SD (word : BitVec 32) (s : SailState) (cfg : SailConfigured s)
    (hints : reservedHint word = false)
    (h0 : bits word 0 7 = 35#7)
    (h1 : bits word 12 3 = 3#3) :
    (runSail (ext_decode word)) s = .ok (.STORE (bits word 25 7 ++ bits word 7 5,
      .Regidx (bits word 20 5),
      .Regidx (bits word 15 5), 8)) s := by
  have hWidth : bits word 12 2 = 3#2 := (memory_fields h1).1
  have hSign : bits word 14 1 = 0#1 := (memory_fields h1).2
  sail_decode_walk s, cfg, hints

end SP1Clean.SailDecode.Symbolic
