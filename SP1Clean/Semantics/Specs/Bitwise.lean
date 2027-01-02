module

public import SP1Clean.Semantics.Specs.BitwiseBytes
public import SP1Clean.Semantics.Specs.U16toU8Bytes

/-! # Word-level bitwise contract

The complete byte certificate retains the operand decomposition and result bytes needed for
arbitrary-row completeness. Pure readout lemmas derive operand/result ranges and RV64 bitwise
meaning. Padding leaves all byte columns free.
-/

@[expose] public section

namespace SP1Clean.BitwiseU16Operation

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The two operand words, the (chip-owned) decomposition + result column struct, the opcode selector
(AND=0, OR=1, XOR=2), and the `is_real` gate — SP1's `eval` params verbatim. -/
structure Inputs (F : Type) where
  /-- First operand in four 16-bit limbs. -/
  b : fields 4 F
  /-- Second operand in four 16-bit limbs. -/
  c : fields 4 F
  /-- Committed byte decompositions and result bytes. -/
  cols : Columns F
  /-- AND = 0, OR = 1, XOR = 2. -/
  opcode : F
  /-- One for an active row, zero for padding. -/
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- The eight little-endian bytes of a word given its low-byte columns: `byte[2i] = low[i]`,
`byte[2i+1] = (w[i] − low[i])·256⁻¹` (SP1's `eval_u16_to_u8_unsafe`). Reducible so it unifies with the
byte expressions `main` feeds the composed `BitwiseOperation`. -/
@[reducible] def decompBytes (w : Word (ZMod p)) (low : Circuits.Types.U16toU8Operation (ZMod p)) :
    Vector (ZMod p) 8 :=
  U16toU8OperationSafe.bytes (256 : ZMod p)⁻¹ w low.low_bytes

/-- Reassemble the eight result bytes into a four-limb word. -/
def resultWord (r : Vector (ZMod p) 8) : Word (ZMod p) :=
  #v[r[0] + r[1] * 256, r[2] + r[3] * 256, r[4] + r[5] * 256, r[6] + r[7] * 256]

/-- Opcode selects AND/OR/XOR and the row gate is binary. Active byte lookups establish
operand bounds; padding imposes no operand-range obligation. -/
def Assumptions (input : Inputs (ZMod p)) : Prop :=
  input.opcode.val < 3 ∧
    (input.is_real = 0 ∨ input.is_real = 1)

/-- Structural contract: the composed `BitwiseOperation.Spec` on the two byte decompositions — on a
real row the eight decomposed bytes are genuine bytes and each result byte is their per-opcode bitwise
combination. Equivalent to the constraint list (so completeness holds). The whole-word semantic readout
is `result_semantic`. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  SP1Clean.BitwiseOperation.Spec
    (⟨decompBytes input.b input.cols.b_low_bytes, decompBytes input.c input.cols.c_low_bytes,
      input.cols.bitwise_operation, input.opcode, input.is_real⟩ :
      SP1Clean.BitwiseOperation.Inputs (ZMod p))

omit [Fact (2 ^ 17 < p)] in
private theorem resultWord_eq_ofBytes (bytes : Vector (ZMod p) 8) :
    resultWord bytes = Word.ofBytes bytes := by
  simp only [resultWord, Word.ofBytes, mul_comm (256 : ZMod p)]

/-- Recombining the low bytes and the derived high bytes recovers the operand.
The field identity holds even before the byte lookup supplies range bounds. -/
private theorem ofBytes_decompBytes (w : Word (ZMod p))
    (low : Circuits.Types.U16toU8Operation (ZMod p)) :
    Word.ofBytes (decompBytes w low) = w :=
  U16toU8OperationSafe.ofBytes_bytes w low.low_bytes

/-- Active byte certificates bound both operands, without caller-supplied word bounds. -/
theorem operands_isU64 {input : Inputs (ZMod p)} (hir : input.is_real = 1)
    (hs : Spec input) : Word.isU64 input.b ∧ Word.isU64 input.c := by
  have bounded := (hs hir).1
  rw [← ofBytes_decompBytes input.b input.cols.b_low_bytes,
    ← ofBytes_decompBytes input.c input.cols.c_low_bytes]
  exact ⟨Word.ofByteFields_isU64 _ (fun i => (bounded i).1),
    Word.ofByteFields_isU64 _ (fun i => (bounded i).2)⟩

omit [Fact (2 ^ 17 < p)] in
private theorem resultBytes_lt {input : Inputs (ZMod p)}
    (hir : input.is_real = 1) (hs : Spec input)
    (hop : input.opcode = 0 ∨ input.opcode = 1 ∨ input.opcode = 2) (i : Fin 8) :
    input.cols.bitwise_operation.result[i].val < 256 := by
  obtain ⟨bounded, hand, hor, hxor⟩ := hs hir
  rcases hop with h | h | h
  · rw [show input.cols.bitwise_operation.result[i].val = _ from hand h i]
    exact byteOp_lt256 0 _ _ (bounded i).1 (bounded i).2
  · rw [show input.cols.bitwise_operation.result[i].val = _ from hor h i]
    exact byteOp_lt256 1 _ _ (bounded i).1 (bounded i).2
  · rw [show input.cols.bitwise_operation.result[i].val = _ from hxor h i]
    exact byteOp_lt256 2 _ _ (bounded i).1 (bounded i).2

/-- **Whole-word readout.** From the structural `Spec` on a real row, the reassembled result word is
the AND/OR/XOR (as 64-bit values) of the two operands. The `BitwiseChip` soundness consumes this. -/
theorem result_semantic (input : Inputs (ZMod p))
    (hir : input.is_real = 1) (hs : Spec input) :
    (input.opcode = 0 →
      Word.toBitVec64 (resultWord input.cols.bitwise_operation.result)
        = Word.toBitVec64 input.b &&& Word.toBitVec64 input.c) ∧
    (input.opcode = 1 →
      Word.toBitVec64 (resultWord input.cols.bitwise_operation.result)
        = Word.toBitVec64 input.b ||| Word.toBitVec64 input.c) ∧
    (input.opcode = 2 →
      Word.toBitVec64 (resultWord input.cols.bitwise_operation.result)
        = Word.toBitVec64 input.b ^^^ Word.toBitVec64 input.c) := by
  obtain ⟨bounded, hand, hor, hxor⟩ := hs hir
  have readB := Word.extract_ofByteFields (decompBytes input.b input.cols.b_low_bytes)
    (fun i => (bounded i).1)
  have readC := Word.extract_ofByteFields (decompBytes input.c input.cols.c_low_bytes)
    (fun i => (bounded i).2)
  rw [ofBytes_decompBytes] at readB readC
  have readResult (op : input.opcode = 0 ∨ input.opcode = 1 ∨ input.opcode = 2) :=
    Word.extract_ofByteFields input.cols.bitwise_operation.result (resultBytes_lt hir hs op)
  rw [resultWord_eq_ofBytes]
  refine ⟨fun h => Word.eq_of_extract_bytes fun i => ?_,
    fun h => Word.eq_of_extract_bytes fun i => ?_, fun h => Word.eq_of_extract_bytes fun i => ?_⟩
  · rw [readResult (.inl h) i, BitVec.extractLsb'_and, readB i, readC i, ← BitVec.ofNat_and]
    exact congrArg (BitVec.ofNat 8) (hand h i)
  · rw [readResult (.inr (.inl h)) i, BitVec.extractLsb'_or, readB i, readC i, ← BitVec.ofNat_or]
    exact congrArg (BitVec.ofNat 8) (hor h i)
  · rw [readResult (.inr (.inr h)) i, BitVec.extractLsb'_xor, readB i, readC i, ← BitVec.ofNat_xor]
    exact congrArg (BitVec.ofNat 8) (hxor h i)

/-- The active result is a bounded word for each supported bitwise opcode. -/
theorem resultWord_isU64 {inp : BitwiseU16Operation.Inputs (ZMod p)}
    (hir : inp.is_real = 1) (hs : BitwiseU16Operation.Spec inp)
    (hop : inp.opcode = 0 ∨ inp.opcode = 1 ∨ inp.opcode = 2) :
    Word.isU64 (BitwiseU16Operation.resultWord inp.cols.bitwise_operation.result) := by
  rw [resultWord_eq_ofBytes]
  exact Word.ofByteFields_isU64 _ (resultBytes_lt hir hs hop)

end SP1Clean.BitwiseU16Operation
