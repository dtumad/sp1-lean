module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.ITypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Readers

/-! # Jalr row and contract

JALR links the return address and clears the low bit of the register-relative target.
-/

@[expose] public section

open Clean

namespace SP1Clean.JalrChip

/-- Native JALR-chip row. Arithmetic and reader blocks use shared native column types. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Base register, destination register and immediate of the indirect jump. -/
  adapter : Circuits.Types.ITypeReader F
  /-- Addition witness for the jump target before clearing its low bit. -/
  add_operation : Circuits.Types.AddOperation F
  /-- Addition of four to the PC to compute the link address. -/
  op_a_operation : Circuits.Types.AddOperation F
  /-- Low bit removed from the JALR target. -/
  lsb : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The committed **I-type** row blocks the JALR chip reads: the `is_real` selector, the CPUState block
`state` (clk + `pc`), and the I-type register adapter `adapter` (the destination `op_a`/`op_a_0` with its
`op_a_memory` write timestamp, the **source register** `op_b` = rs1 with its `op_b_memory` read block, and
the immediate word `op_c_imm`). Unlike JAL the jump base is a register operand (rs1) carried in the
adapter's `op_b_memory.prev_value`, not the program counter. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ITypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- Component-wise evaluation of the completed JALR row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ is_real := Eval.eval env cols.is_real,
         state := Eval.eval env cols.state,
         adapter := Eval.eval env cols.adapter,
         add_operation := Eval.eval env cols.add_operation,
         op_a_operation := Eval.eval env cols.op_a_operation,
         lsb := Eval.eval env cols.lsb } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The rs1 register value as a 4-limb word — the `op_b` source read's prior value, the `a` operand of the
jump `AddOperation` (`rs1 + imm = target`). -/
def rs1Word (cols : Columns (ZMod p)) : Word (ZMod p) :=
  #v[cols.adapter.op_b_memory.prev_value[0], cols.adapter.op_b_memory.prev_value[1],
     cols.adapter.op_b_memory.prev_value[2], cols.adapter.op_b_memory.prev_value[3]]

/-- The program counter as a 4-limb word (the three committed `pc` limbs + a zero high limb): the `a`
operand of the link `AddOperation` (`pc + 4 = link`). -/
def pcWord (cols : Columns (ZMod p)) : Word (ZMod p) :=
  #v[cols.state.pc[0], cols.state.pc[1], cols.state.pc[2], 0]

/-- The committed, **LSB-cleared** next-pc word the chip feeds `CPUState` — the jump target
`add_operation.value` with its low bit removed (`value[0] - lsb`), faithful to RISC-V JALR's
`(rs1 + imm) & ~1` and the Sail `BitVec.update target 0 0#1`. Named by the `Spec`'s LSB-clearing
conjunct and the Sail bridge. -/
def nextPcWord (cols : Columns (ZMod p)) : Word (ZMod p) :=
  #v[cols.add_operation.value[0] - cols.lsb, cols.add_operation.value[1],
     cols.add_operation.value[2], 0]

/-- Semantic contract for the JALR row, composed from the I-type reader sub-`Spec` plus the
`is_real`-gated jump/link semantics. On a real row: the jump target `add_operation.value = rs1 + op_c_imm`
(`op_c_imm` is the sign-extended 12-bit immediate — the `BitVec 12` ↔ word relation is a received decode
fact, supplied at the Sail bridge) and — when `rd ≠ x0` (`op_a_0 = 0`) — the link-address write
`op_a_operation.value = pc + 4`. The committed next_pc is the LSB-cleared
`nextPcWord`. The penultimate conjunct records that this cleared low limb (`add_operation.value[0] - lsb`)
is divisible by 4 — i.e. the jump target is 4-byte aligned — forced by the in-circuit alignment
`Range` byte-lookup (`(value[0] - lsb) · 4⁻¹ < 2^14`); the Sail bridge lifts it to the whole word.
The final conjunct exposes the **LSB-clearing relation** itself — the committed `nextPcWord` is the
jump target with bit 0 cleared (`~~~1#64 &&&`, the Sail-free form of `BitVec.update _ 0 0#1`) — so the
Sail bridge *derives* it from this `Spec` rather than assuming it. Vacuous on padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.ITypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := 47,
      wv0 := cols.op_a_operation.value[0], wv1 := cols.op_a_operation.value[1],
      wv2 := cols.op_a_operation.value[2], wv3 := cols.op_a_operation.value[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 cols.add_operation.value
      = Word.toBitVec64 (rs1Word cols) + Word.toBitVec64 cols.adapter.op_c_imm) ∧
  (input.is_real = 1 → cols.adapter.op_a_0 = 0 →
    Word.toBitVec64 cols.op_a_operation.value
      = Word.toBitVec64 (pcWord cols) + Word.toBitVec64 (#v[4, 0, 0, 0] : Word (ZMod p))) ∧
  (input.is_real = 1 → (cols.add_operation.value[0] - cols.lsb).val % 4 = 0) ∧
  (input.is_real = 1 →
    Word.toBitVec64 (nextPcWord cols) = ~~~(1#64) &&& Word.toBitVec64 cols.add_operation.value)

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- Operands are 64-bit.  The pinned Rust padding gate and the
`is_real`/`lsb` boolean gates are represented in `main`, so none is assumed at
the verifier boundary. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.adapter.op_c_imm ∧
  Word.isU64 (#v[input.adapter.op_b_memory.prev_value[0], input.adapter.op_b_memory.prev_value[1],
    input.adapter.op_b_memory.prev_value[2], input.adapter.op_b_memory.prev_value[3]] : Word (ZMod p)) ∧
  Word.isU64 (#v[input.state.pc[0], input.state.pc[1], input.state.pc[2], 0] : Word (ZMod p))

end SP1Clean.JalrChip
