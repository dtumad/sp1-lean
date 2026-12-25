module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.JTypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Readers

/-! # Jal row and contract

JAL links the return address and selects the PC-relative jump target.
-/

@[expose] public section

open Clean

namespace SP1Clean.JalChip

/-- Native JAL-chip row. Arithmetic and reader blocks use shared native column types. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Destination register and jump immediate from the J-type adapter. -/
  adapter : Circuits.Types.JTypeReader F
  /-- Addition witness for the jump target. -/
  add_operation : Circuits.Types.AddOperation F
  /-- Addition of four to the PC to compute the link address. -/
  op_a_operation : Circuits.Types.AddOperation F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The committed **J-type** row blocks the chip reads: the `is_real` selector, the CPUState block
`state` (clk + `pc`), and the J-type register adapter `adapter` (the destination `op_a`/`op_a_0`, its
`op_a_memory` timestamp, and the two immediate words `op_b_imm`/`op_c_imm`). Unlike the ALU chips there
are **no** `op_b_val`/`op_c_val` register operands — both source operands are immediates carried in the
adapter. -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.JTypeReader F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- Component-wise evaluation of the completed JAL row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ is_real := Eval.eval env cols.is_real,
         state := Eval.eval env cols.state,
         adapter := Eval.eval env cols.adapter,
         add_operation := Eval.eval env cols.add_operation,
         op_a_operation := Eval.eval env cols.op_a_operation } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The program counter as a 4-limb word (the three committed `pc` limbs + a zero high limb): the `a`
operand both of the chip's `AddOperation`s add to (`pc + imm = next_pc`, `pc + 4 = link`). -/
def pcWord (cols : Columns (ZMod p)) : Word (ZMod p) :=
  #v[cols.state.pc[0], cols.state.pc[1], cols.state.pc[2], 0]

/-- Semantic contract for the JAL row, composed from the J-type reader sub-`Spec` plus the
`is_real`-gated jump/link semantics. On a real row: the jump target `add_operation.value = pc + op_b_imm`
(`op_b_imm` is the sign-extended 21-bit immediate — the actual `BitVec 21` ↔ word relation is a received
decode fact, supplied at the Sail bridge), and — when `rd ≠ x0` (`op_a_0 = 0`) — the link-address write
`op_a_operation.value = pc + 4`. The final conjunct records that the jump target's low limb
(`add_operation.value[0]`) is divisible by 4 — i.e. the target is 4-byte aligned — forced by the
in-circuit alignment `Range` byte-lookup (`value[0] · 4⁻¹ < 2^14`); the Sail bridge lifts it to the whole
word (so alignment is no longer an assumed bridge precondition). Vacuous on padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.JTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := 46,
      wv0 := cols.op_a_operation.value[0], wv1 := cols.op_a_operation.value[1],
      wv2 := cols.op_a_operation.value[2], wv3 := cols.op_a_operation.value[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_real = 1 →
    Word.toBitVec64 cols.add_operation.value
      = Word.toBitVec64 (pcWord cols) + Word.toBitVec64 cols.adapter.op_b_imm) ∧
  (input.is_real = 1 → cols.adapter.op_a_0 = 0 →
    Word.toBitVec64 cols.op_a_operation.value
      = Word.toBitVec64 (pcWord cols) + Word.toBitVec64 (#v[4, 0, 0, 0] : Word (ZMod p))) ∧
  (input.is_real = 1 → (cols.add_operation.value[0]).val % 4 = 0)

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The two addition operands are 64-bit. The pinned Rust padding gate and
`is_real` boolean gate are both represented in `main`, so neither is assumed
at the verifier boundary. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.adapter.op_b_imm ∧
  Word.isU64
    (#v[input.state.pc[0], input.state.pc[1],
      input.state.pc[2], 0] : Word (ZMod p))

end SP1Clean.JalChip
