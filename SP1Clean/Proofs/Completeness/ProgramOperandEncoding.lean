module

public import SP1Clean.Proofs.Completeness.InstructionEventOperands
public import SP1Clean.FormalModel.TraceGen.Inputs
public import SP1Clean.Semantics.Execution.ProgramTable
public import SP1Clean.Math.SP1Field

/-! # Agreement of the instruction and ROM operand encodings

A packed event and a decoded ROM row use the same PC, register and word limbs.
The five-bit register bound also makes the natural and field x0 tests agree.
-/

public section

namespace SP1Clean.TraceGen.InstructionEvent
open Semantics Soundness.Target LeanRV64D

/-- Retaining the three physical PC limbs agrees with the fixed ROM encoding. -/
theorem packed_pc (clock : ℕ) (pc : BitVec 64) :
    (cpuStateCols (p := SP1Prime) clock pc.toNat).pc = ProgramTable.pcLimbs pc := by
  simp only [cpuStateCols,ProgramTable.pcLimbs,bitVecToWord,BitVec.extractLsb'_toNat]
  rfl

/-- The natural register index used by the reader is the Sail register field. -/
theorem packed_register (r : regidx) : ((regidxBits r).toNat : SP1Field) = regidxVal r := by
  cases r
  rfl

/-- Register zero is detected identically before and after casting to the field. -/
theorem packed_zero (r : regidx) : (regidxBits r).toNat = 0 ↔ regidxVal (p := SP1Prime) r = 0 := by
  obtain ⟨bits⟩ := r
  have bound : bits.toNat < SP1Prime := bits.isLt.trans (by decide)
  change bits.toNat = 0 ↔ (bits.toNat : SP1Field) = 0
  rw [← ZMod.val_eq_zero,ZMod.val_natCast_of_lt bound]

/-- A register in an ALU word operand has three zero high limbs. -/
theorem packed_register_word (r : regidx) :
    wordOfNat (p := SP1Prime) (regidxBits r).toNat = #v[regidxVal r,0,0,0] := by
  obtain ⟨bits⟩ := r
  have small : bits.toNat < 32 := bits.isLt
  simp only [regidxBits,wordOfNat,regidxVal,Nat.mod_eq_of_lt (show bits.toNat < 2^16 by omega),
    Nat.div_eq_of_lt (show bits.toNat < 2^16 by omega),Nat.div_eq_of_lt (show bits.toNat < 2^32 by omega),
    Nat.div_eq_of_lt (show bits.toNat < 2^48 by omega),Nat.zero_mod,Nat.cast_zero]

/-- Packed immediates use the low-to-high word limbs of the complete architectural value. -/
theorem packed_word (value : BitVec 64) : wordOfNat (p := SP1Prime) value.toNat = bitVecToWord value := by
  simp only [wordOfNat,bitVecToWord,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one]

end SP1Clean.TraceGen.InstructionEvent
