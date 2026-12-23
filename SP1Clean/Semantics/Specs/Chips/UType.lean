module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.AddSub
public import SP1Clean.Circuits.Types.JTypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Readers
public import SP1Clean.Semantics.ISA.RV64

/-! # UType row and contract

LUI and AUIPC write the upper immediate or the result of adding it to the program counter.
-/

@[expose] public section

open Clean

namespace SP1Clean.UTypeChip

/-- Native U-type chip row. Arithmetic and reader blocks use shared native column types. -/
structure Columns (F : Type) where
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Destination register and upper immediate from the J-type adapter. -/
  adapter : Circuits.Types.JTypeReader F
  /-- The three PC limbs for AUIPC, or three zero limbs for LUI. -/
  addend : Vector F 3
  /-- Addition witness for the destination word. -/
  add_operation : Circuits.Types.AddOperation F
  /-- Selects AUIPC when set and LUI otherwise. -/
  is_auipc : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

/-- The committed **U-type** row blocks the chip reads: the `is_real` selector, the CPUState block `state`
(clk + `pc`), the J-type register adapter `adapter` (the destination `op_a`/`op_a_0`, its `op_a_memory`
timestamp, and the two immediate words `op_b_imm`/`op_c_imm`), and the variant selector `is_auipc`
(`1` = AUIPC, `0` = LUI). Like JAL there are **no** register operands — the immediate is carried in the
adapter; unlike JAL the chip additionally commits `is_auipc` (and the `addend` column, in the output
`Columns`). -/
structure Inputs (F : Type) where
  is_real : F
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.JTypeReader F
  is_auipc : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_auipc] Inputs.is_auipc
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.state] Inputs.state

/-- Component-wise evaluation of UType's independent input row. -/
theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ is_real := Eval.eval env input.is_real, state := Eval.eval env input.state,
         adapter := Eval.eval env input.adapter,
         is_auipc := Eval.eval env input.is_auipc } : Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of UType's completed output row. -/
theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ is_real := Eval.eval env cols.is_real,
         state := Eval.eval env cols.state, adapter := Eval.eval env cols.adapter,
         addend := Eval.eval env cols.addend,
         add_operation := Eval.eval env cols.add_operation,
         is_auipc := Eval.eval env cols.is_auipc } : Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- `RV64.auipc imm pc = pc + RV64.lui imm` (AUIPC's offset is `RV64.lui`'s value added to `pc`). -/
lemma auipc_eq_add_lui (imm : BitVec 20) (pcv : BitVec 64) :
    RV64.auipc imm pcv = pcv + RV64.lui imm := by
  rw [RV64.auipc, RV64.lui]
  exact BitVec.add_comm _ _

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The program counter as a 4-limb word (the three committed `pc` limbs + a zero high limb): the `a`
operand of the chip's `AddOperation` for AUIPC (`pc + imm`). -/
def pcWord (cols : Columns (ZMod p)) : Word (ZMod p) :=
  #v[cols.state.pc[0], cols.state.pc[1], cols.state.pc[2], 0]

/-- The 20-bit U-type immediate recovered from the committed `op_b_imm` limbs (the high 20 bits of the
constrained 32-bit immediate). Appears identically in the chip's decode `Assumption` (LHS) and the `Spec`
(the `RV64.lui`/`RV64.auipc` argument), so the proofs never unfold its extraction formula. -/
def immOf (adapter : Circuits.Types.JTypeReader (ZMod p)) : BitVec 20 :=
  BitVec.ofNat 20 (adapter.op_b_imm[0].val / 4096 + adapter.op_b_imm[1].val * 16)

/-- Semantic contract for the U-type row, composed from the J-type reader sub-`Spec` plus the
`is_real`-gated, flag-gated `RV64.lui`/`RV64.auipc` semantics (mirroring `MulChip`'s flag-gated form).
On a real
row with `rd ≠ x0` (`op_a_0 = 0`, where the additive `is_real - op_a_0` gate fires): LUI (`is_auipc = 0`)
writes `RV64.lui imm`, AUIPC (`is_auipc = 1`) writes `RV64.auipc imm pc`, with `imm := immOf adapter` and
`pc := toBitVec64 pcWord`. The `op_b_imm` ↔ `imm` decode relation is a chip `Assumption` (a trace/program-ROM
guarantee). Vacuous on padding. -/
def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.JTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc, opcode := input.is_auipc * 48 + (1 - input.is_auipc) * 49,
      wv0 := cols.add_operation.value[0], wv1 := cols.add_operation.value[1],
      wv2 := cols.add_operation.value[2], wv3 := cols.add_operation.value[3] } ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_auipc = 0 ∨ input.is_auipc = 1) ∧
  (input.is_real = 1 → cols.adapter.op_a_0 = 0 → input.is_auipc = 0 →
    Word.toBitVec64 cols.add_operation.value = RV64.lui (immOf cols.adapter)) ∧
  (input.is_real = 1 → cols.adapter.op_a_0 = 0 → input.is_auipc = 1 →
    Word.toBitVec64 cols.add_operation.value
      = RV64.auipc (immOf cols.adapter) (Word.toBitVec64 (pcWord cols)))

/-- Operands `isU64`; the decode fact `op_b_imm = RV64.lui (immOf adapter)` (the committed immediate
is `sign_extend (imm << 12)`) is a trace/program-ROM guarantee. `is_real`/`is_auipc` booleanity and
the padding convention `is_real = 0 → op_a_0 = 0` are proven from the pinned Rust AIR gates. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.adapter.op_b_imm ∧
  Word.isU64 (#v[input.state.pc[0], input.state.pc[1], input.state.pc[2], 0] : Word (ZMod p)) ∧
  Word.toBitVec64 input.adapter.op_b_imm = RV64.lui (immOf input.adapter)

/-- Honest prover-side row well-formedness. The immediate + program-counter words `isU64`, `is_real`/
`is_auipc` binary, and the exact destination form
`op_a_0 = 0 ∨ (is_real = 1 ∧ op_a_0 = 1)` (including real `rd = x0` rows while forcing padding's
zero convention), the CPUState clock bounds + op_a register-access timestamp bounds, and the decode
fact. -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  Word.isU64 input.adapter.op_b_imm ∧
  Word.isU64 (#v[input.state.pc[0], input.state.pc[1], input.state.pc[2], 0] : Word (ZMod p)) ∧
  -- (Option B pure-read JTypeReader) the op_a read-prior `isU64`, for the reader's op_a memory pull
  -- completeness (its `Spec` now derives + owes the read-prior `isU64`).
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (input.is_auipc = 0 ∨ input.is_auipc = 1) ∧
  (input.adapter.op_a_0 = 0 ∨ (input.is_real = 1 ∧ input.adapter.op_a_0 = 1)) ∧
  Readers.CPUState.Spec (Readers.CPUState.sequential input.state input.is_real) ∧
  Readers.RegisterAccessCols.Spec
    ⟨input.adapter.op_a_memory, input.is_real,
      input.state.clkLow + 4⟩ ∧
  Word.toBitVec64 input.adapter.op_b_imm = RV64.lui (immOf input.adapter) ∧
  (input.is_real = 1 → input.adapter.op_a.val < 32 ∧ input.state.pc[0].val < 2 ^ 16 ∧
    input.state.pc[1].val < 2 ^ 16 ∧ input.state.pc[2].val < 2 ^ 16) ∧
  -- G1: the pulled prior record's 24-bit access clock (`Channels.MemoryMsg.ClkBound`, the clock half of
  -- the memory channel's `Guarantees`) — the `JTypeReader` op_a read-prior pull's completeness must
  -- exhibit the guarantee it consumes. Soundness *derives* it there from the pull itself.
  (input.is_real = 1 → input.adapter.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24)

end SP1Clean.UTypeChip
