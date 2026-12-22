module

public import SP1Clean.Math.Word
public import SP1Clean.Circuits.Channels.BusMessages
public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.RTypeReader
public import SP1Clean.Circuits.Types.ALUTypeReader
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.JTypeReader
public import Clean.Circuit.Basic
import Clean.Utils.Tactics.ProvableStructDeriving

/-! # Consolidated specs — reader circuits

The `Inputs` structs and semantic `Spec`s for the nine register-adapter / state reader families
(`CPUState`, `RegisterAccessTimestamp`, `RegisterAccessCols`, `RTypeReader`, `ALUTypeReader`,
`ALUTypeReaderImmutable`, `ITypeReader`, `ITypeReaderImmutable`, `JTypeReader`). These contracts depend
only on word arithmetic, bus messages and native column types. Chip contracts compose them with
the independent operation contracts. -/

@[expose] public section

open Clean

namespace SP1Clean.Readers

/-- Component-wise evaluation of a register-access column block. -/
@[circuit_norm] theorem evalRegisterAccessColumns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Circuits.Types.RegisterAccessCols (Expression F)) :
    Eval.eval env cols =
      ({ prev_value := Eval.eval env cols.prev_value
         access_timestamp := Eval.eval env cols.access_timestamp } :
        Circuits.Types.RegisterAccessCols F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

/-- Component-wise evaluation of the I-type adapter row shared by loads and stores.  Keeping this
folded avoids repeatedly unfolding the derived `ProvableStruct` instance in parent-chip proofs. -/
@[circuit_norm] theorem evalITypeColumns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Circuits.Types.ITypeReader (Expression F)) :
    Eval.eval env cols =
      ({ op_a := Eval.eval env cols.op_a
         op_a_memory := Eval.eval env cols.op_a_memory
         op_a_0 := Eval.eval env cols.op_a_0
         op_b := Eval.eval env cols.op_b
         op_b_memory := Eval.eval env cols.op_b_memory
         op_c_imm := Eval.eval env cols.op_c_imm } :
        Circuits.Types.ITypeReader F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

end SP1Clean.Readers

namespace SP1Clean.Readers.RegisterAccessTimestamp
variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The chip supplies the timestamp witness and the clock of the operand access. -/
structure Inputs (F : Type) where
  /-- Witness for the difference from the previous access time. -/
  cols : Circuits.Types.RegisterAccessTimestamp F
  /-- Enables the timestamp range checks on an active row. -/
  is_real : F
  /-- Low clock limb plus the operand offset, 4 for `op_a`, 3 for `op_b` or 2 for `op_c`. -/
  clk_target : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract: the two timestamp byte bounds, **`is_real`-gated** — the 16-bit `Range` on
`diff_low_limb` and the `U8Range` (`< 256`) on the scaled high part. Soundness *derives* them from the
byte-bus pull `Guarantees`; completeness *consumes* them. Mirrors `CPUState.Spec`. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  input.is_real = 1 →
    input.cols.diff_low_limb.val < 2 ^ 16 ∧
      ((input.clk_target - input.cols.prev_low - 1 - input.cols.diff_low_limb)
        * (65536 : ZMod p)⁻¹).val < 2 ^ 8

end SP1Clean.Readers.RegisterAccessTimestamp

namespace SP1Clean.Readers.RegisterAccessCols

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The register value and timestamp belong to the same operand access. -/
structure Inputs (F : Type) where
  /-- Previous register word and the witness for its access time. -/
  cols : Circuits.Types.RegisterAccessCols F
  is_real : F
  clk_target : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract: just the composed timestamp sub-assertion's two byte bounds (over
`cols.access_timestamp`). SP1's register-access read imposes no local well-formedness on `prev_value`
(`crates/core/machine/src/air/memory.rs`): the operand's `isU64` is *received* from the writer via the
offline-memory balance, not established here. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  RegisterAccessTimestamp.Spec
    { cols := input.cols.access_timestamp, is_real := input.is_real, clk_target := input.clk_target }
end SP1Clean.Readers.RegisterAccessCols

namespace SP1Clean.Readers.RTypeReader

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Arguments for an R-type operation with two source registers and a destination write. -/
structure Inputs (F : Type) where
  /-- Register indices, zero selector and access witnesses supplied by the chip. -/
  cols : Circuits.Types.RTypeReader F
  /-- Active-row selector for the register adapter. -/
  is_real : F
  /-- Enables the instruction fetch on the Program channel. -/
  is_trusted : F
  /-- High limb of the instruction clock used for register accesses. -/
  clk_high : F
  /-- Low clock limb before adding the operand-specific offset. -/
  clk_low : F
  /-- Three limbs of the instruction address sent to the Program channel. -/
  pc : fields 3 F
  /-- Instruction code matched by the Program lookup. -/
  opcode : F
  /-- Least significant 16 bits of the destination word. -/
  wv0 : F
  /-- Bits 16 through 31 of the destination word. -/
  wv1 : F
  /-- Bits 32 through 47 of the destination word. -/
  wv2 : F
  /-- Most significant 16 bits of the destination word. -/
  wv3 : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- The local gates force a zero write for x0 and a binary zero selector.
Register accesses carry byte bounds at clock offsets 4, 3 and 2. A trusted
Program fetch bounds the destination and PC. On real rows the three Memory
reads supply bounded prior words and clock limbs. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  (input.cols.op_a_0 * input.wv0 = 0 ∧ input.cols.op_a_0 * input.wv1 = 0 ∧
      input.cols.op_a_0 * input.wv2 = 0 ∧ input.cols.op_a_0 * input.wv3 = 0) ∧
    (input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1) ∧
    RegisterAccessCols.Spec ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_b_memory, input.is_real, input.clk_low + 3⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_c_memory, input.is_real, input.clk_low + 2⟩ ∧
    -- The Program channel bounds the destination index and PC limbs on trusted rows.
    (input.is_trusted = 1 → input.cols.op_a.val < 32 ∧
      input.pc[0].val < 2 ^ 16 ∧ input.pc[1].val < 2 ^ 16 ∧ input.pc[2].val < 2 ^ 16) ∧
    -- Each Memory read establishes the prior word and both 24-bit clock bounds. The latter let
    -- TimeExtraction lift field differences to strict natural clock order.
    (input.is_real = 1 → Word.isU64 input.cols.op_a_memory.prev_value ∧
      Word.isU64 input.cols.op_b_memory.prev_value ∧ Word.isU64 input.cols.op_c_memory.prev_value ∧
      input.cols.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
      input.cols.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
      input.cols.op_c_memory.access_timestamp.prev_low.val < 2 ^ 24)

/-- The Program-bus fetch message this reader pulls, as a `ProgramMsg` value — the R-type form: both
operands are register indices (`#v[reg, 0, 0, 0]`), `imm_b = imm_c = 0`. It is definitionally the
reader `main`'s pull message and is reused by the global program-grounding theorem. -/
def progMsgOf (input : Inputs (ZMod p)) : SP1Clean.Channels.ProgramMsg (ZMod p) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
   input.cols.op_a, #v[input.cols.op_b, 0, 0, 0], #v[input.cols.op_c, 0, 0, 0],
   input.cols.op_a_0, 0, 0⟩

end SP1Clean.Readers.RTypeReader

namespace SP1Clean.Readers.ALUTypeReader

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Arguments for an ALU write. Operand `op_c` can be a register or an immediate. -/
structure Inputs (F : Type) where
  /-- Register access witnesses, `op_c` word and immediate selector. -/
  cols : Circuits.Types.ALUTypeReader F
  is_real : F
  is_trusted : F
  clk_high : F
  clk_low : F
  pc : fields 3 F
  opcode : F
  wv0 : F
  wv1 : F
  wv2 : F
  wv3 : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract for the ALU-type adapter. The `RTypeReader` content (the four `op_a_0` zeroing
gates, the `op_a_0` binary fact, and the op_a/op_b timestamp byte bounds, `is_real`-gated) **plus** the
immediate machinery: `imm_c` is boolean off padding (`(is_real - 1) * imm_c = 0`), the op_c access
multiplicity `is_real - imm_c` is boolean, when `imm_c = 1` the op_c "read" is pinned to the immediate
(`imm_c * (op_c_memory.prev_value[i] - op_c[i]) = 0`), and the op_c timestamp byte bounds are gated by
`is_real - imm_c` (no register read for an immediate). -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  (input.cols.op_a_0 * input.wv0 = 0 ∧ input.cols.op_a_0 * input.wv1 = 0 ∧
      input.cols.op_a_0 * input.wv2 = 0 ∧ input.cols.op_a_0 * input.wv3 = 0) ∧
    (input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1) ∧
    (input.is_real - 1) * input.cols.imm_c = 0 ∧
    (input.is_real - input.cols.imm_c = 0 ∨ input.is_real - input.cols.imm_c = 1) ∧
    (input.cols.imm_c * (input.cols.op_c_memory.prev_value[0] - input.cols.op_c[0]) = 0 ∧
      input.cols.imm_c * (input.cols.op_c_memory.prev_value[1] - input.cols.op_c[1]) = 0 ∧
      input.cols.imm_c * (input.cols.op_c_memory.prev_value[2] - input.cols.op_c[2]) = 0 ∧
      input.cols.imm_c * (input.cols.op_c_memory.prev_value[3] - input.cols.op_c[3]) = 0) ∧
    RegisterAccessCols.Spec ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_b_memory, input.is_real, input.clk_low + 3⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_c_memory, input.is_real - input.cols.imm_c, input.clk_low + 2⟩ ∧
    -- The Program fetch supplies these decode bounds.
    (input.is_trusted = 1 → input.cols.op_a.val < 32 ∧
      input.pc[0].val < 2 ^ 16 ∧ input.pc[1].val < 2 ^ 16 ∧ input.pc[2].val < 2 ^ 16) ∧
    -- Memory supplies the prior words and 24-bit clock bounds. Operand C reads a register only when
    -- is_real - imm_c is active.
    (input.is_real = 1 → Word.isU64 input.cols.op_a_memory.prev_value ∧
      Word.isU64 input.cols.op_b_memory.prev_value ∧
      input.cols.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
      input.cols.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24) ∧
    (input.is_real - input.cols.imm_c = 1 → Word.isU64 input.cols.op_c_memory.prev_value ∧
      input.cols.op_c_memory.access_timestamp.prev_low.val < 2 ^ 24)

/-- The Program-bus fetch message this reader pulls — the ALU form: op_b a register index
(`#v[reg, 0, 0, 0]`), op_c a full `Word` (register or immediate), `imm_c` a decoded flag. Defeq to the
`eval` of the reader `main`'s pull message. -/
def progMsgOf (input : Inputs (ZMod p)) : SP1Clean.Channels.ProgramMsg (ZMod p) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
   input.cols.op_a, #v[input.cols.op_b, 0, 0, 0], input.cols.op_c,
   input.cols.op_a_0, 0, input.cols.imm_c⟩

end SP1Clean.Readers.ALUTypeReader

namespace SP1Clean.Readers.ALUTypeReaderImmutable

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The `x0` adapter reads `op_a` and discards the ALU result. Operand `op_c` can be an immediate. -/
structure Inputs (F : Type) where
  cols : Circuits.Types.ALUTypeReader F
  is_real : F
  is_trusted : F
  clk_high : F
  clk_low : F
  pc : fields 3 F
  opcode : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract for the immutable ALU-type adapter. The four `op_a_0` zeroing gates pin the **read**
value of `x0` to `0` (`op_a_0 * op_a_memory.prev_value_i = 0`, vs the mutable reader's `op_a_0 * wv_i = 0`),
the `op_a_0` binary fact, **plus** the immediate machinery (mirrors `ALUTypeReader.Spec`): `imm_c` boolean
off padding, the op_c access multiplicity `is_real - imm_c` boolean, the immediate-consistency gates
(`imm_c * (op_c_memory.prev_value_i - op_c_i) = 0`), and the op_a/op_b/op_c timestamp byte bounds (op_c
gated `is_real - imm_c`). -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  (input.cols.op_a_0 * input.cols.op_a_memory.prev_value[0] = 0 ∧
      input.cols.op_a_0 * input.cols.op_a_memory.prev_value[1] = 0 ∧
      input.cols.op_a_0 * input.cols.op_a_memory.prev_value[2] = 0 ∧
      input.cols.op_a_0 * input.cols.op_a_memory.prev_value[3] = 0) ∧
    (input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1) ∧
    (input.is_real - 1) * input.cols.imm_c = 0 ∧
    (input.is_real - input.cols.imm_c = 0 ∨ input.is_real - input.cols.imm_c = 1) ∧
    (input.cols.imm_c * (input.cols.op_c_memory.prev_value[0] - input.cols.op_c[0]) = 0 ∧
      input.cols.imm_c * (input.cols.op_c_memory.prev_value[1] - input.cols.op_c[1]) = 0 ∧
      input.cols.imm_c * (input.cols.op_c_memory.prev_value[2] - input.cols.op_c[2]) = 0 ∧
      input.cols.imm_c * (input.cols.op_c_memory.prev_value[3] - input.cols.op_c[3]) = 0) ∧
    RegisterAccessCols.Spec ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_b_memory, input.is_real, input.clk_low + 3⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_c_memory, input.is_real - input.cols.imm_c, input.clk_low + 2⟩ ∧
    -- The Program fetch supplies these decode bounds.
    (input.is_trusted = 1 → input.cols.op_a.val < 32 ∧
      input.pc[0].val < 2 ^ 16 ∧ input.pc[1].val < 2 ^ 16 ∧ input.pc[2].val < 2 ^ 16) ∧
    -- Memory supplies the prior words and 24-bit clock bounds. Operand C reads a register only when
    -- is_real - imm_c is active.
    (input.is_real = 1 → Word.isU64 input.cols.op_a_memory.prev_value ∧
      Word.isU64 input.cols.op_b_memory.prev_value ∧
      input.cols.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
      input.cols.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24) ∧
    (input.is_real - input.cols.imm_c = 1 → Word.isU64 input.cols.op_c_memory.prev_value ∧
      input.cols.op_c_memory.access_timestamp.prev_low.val < 2 ^ 24)

/-- The Program-bus fetch message this reader pulls — the immutable-ALU form (same fetch as
`ALUTypeReader`; op_a is a discarded source read). Defeq to the `eval` of the reader `main`'s pull. -/
def progMsgOf (input : Inputs (ZMod p)) : SP1Clean.Channels.ProgramMsg (ZMod p) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
   input.cols.op_a, #v[input.cols.op_b, 0, 0, 0], input.cols.op_c,
   input.cols.op_a_0, 0, input.cols.imm_c⟩

end SP1Clean.Readers.ALUTypeReaderImmutable

namespace SP1Clean.Readers.ITypeReader

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The adapter reads `op_b` and writes `op_a`. Operand `op_c` is an immediate. -/
structure Inputs (F : Type) where
  /-- Register access witnesses and immediate operand. -/
  cols : Circuits.Types.ITypeReader F
  is_real : F
  is_trusted : F
  clk_high : F
  clk_low : F
  pc : fields 3 F
  opcode : F
  wv0 : F
  wv1 : F
  wv2 : F
  wv3 : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract for the I-type adapter (op_a a destination write). The four `op_a_0` zeroing gates
(`op_a_0 * wv_i = 0`, the `rd = x0 ⇒ write 0` rule), the Program-row-derived `op_a_0` binary fact on
trusted rows, and the op_a/op_b timestamp byte bounds (`is_real`-gated, access clocks `clk_low + 4/3`).
No op_c register access (it is the immediate). The register index bounds + value `isU64` stay non-local
(received facts; trace level).

Upstream SP1's `ITypeReader` does not emit a standalone `op_a_0` boolean constraint. It obtains that
fact from the Program interaction. Trusted Core chips pass `is_trusted = is_real`; chips which need a
padding value constrain it at the chip boundary. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  (input.cols.op_a_0 * input.wv0 = 0 ∧ input.cols.op_a_0 * input.wv1 = 0 ∧
      input.cols.op_a_0 * input.wv2 = 0 ∧ input.cols.op_a_0 * input.wv3 = 0) ∧
    (input.is_trusted = 1 → input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1) ∧
    RegisterAccessCols.Spec ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_b_memory, input.is_real, input.clk_low + 3⟩ ∧
    -- The Program fetch supplies these decode bounds.
    (input.is_trusted = 1 → input.cols.op_a.val < 32 ∧
      input.pc[0].val < 2 ^ 16 ∧ input.pc[1].val < 2 ^ 16 ∧ input.pc[2].val < 2 ^ 16) ∧
    -- Both Memory reads bound the prior words and their clock limbs on active rows.
    (input.is_real = 1 → Word.isU64 input.cols.op_a_memory.prev_value ∧
      Word.isU64 input.cols.op_b_memory.prev_value ∧
      input.cols.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
      input.cols.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24)

omit [Fact (2 ^ 17 < p)] in
/-- The destination-zero flag is boolean when the Program row marks this reader input trusted.
Keep this projection behind a named lemma so parent-chip proofs do not normalize the full reader
contract merely to select its second conjunct. -/
theorem opA0_binary_of_spec (input : Inputs (ZMod p)) (spec : Spec input)
    (trusted : input.is_trusted = 1) :
    input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1 :=
  spec.2.1 trusted

/-- The Program-bus fetch message this reader pulls — the I-type form: op_b a register index
(`#v[reg, 0, 0, 0]`), op_c the immediate `op_c_imm` (a `Word`), `imm_c = 1`. Defeq to the `eval` of the
reader `main`'s pull message. -/
def progMsgOf (input : Inputs (ZMod p)) : SP1Clean.Channels.ProgramMsg (ZMod p) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
   input.cols.op_a, #v[input.cols.op_b, 0, 0, 0], input.cols.op_c_imm,
   input.cols.op_a_0, 0, 1⟩

end SP1Clean.Readers.ITypeReader

namespace SP1Clean.Readers.ITypeReaderImmutable

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Both `op_a` and `op_b` are sources, as in a store. Operand `op_c` is an immediate. -/
structure Inputs (F : Type) where
  cols : Circuits.Types.ITypeReader F
  is_real : F
  is_trusted : F
  clk_high : F
  clk_low : F
  pc : fields 3 F
  opcode : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract for the immutable I-type adapter. The four `op_a_0` zeroing gates pin the **read**
value of `x0` to `0` (`op_a_0 * op_a_memory.prev_value_i = 0`), the Program-row-derived `op_a_0`
binary fact on trusted rows, and the op_a/op_b timestamp byte bounds (`is_real`-gated, access clocks
`clk_low + 4/3`). As in upstream SP1, no standalone local boolean gate strengthens the reader AIR. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  (input.cols.op_a_0 * input.cols.op_a_memory.prev_value[0] = 0 ∧
      input.cols.op_a_0 * input.cols.op_a_memory.prev_value[1] = 0 ∧
      input.cols.op_a_0 * input.cols.op_a_memory.prev_value[2] = 0 ∧
      input.cols.op_a_0 * input.cols.op_a_memory.prev_value[3] = 0) ∧
    (input.is_trusted = 1 → input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1) ∧
    RegisterAccessCols.Spec ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩ ∧
    RegisterAccessCols.Spec ⟨input.cols.op_b_memory, input.is_real, input.clk_low + 3⟩ ∧
    -- The Program fetch supplies these decode bounds.
    (input.is_trusted = 1 → input.cols.op_a.val < 32 ∧
      input.pc[0].val < 2 ^ 16 ∧ input.pc[1].val < 2 ^ 16 ∧ input.pc[2].val < 2 ^ 16) ∧
    -- Both Memory reads bound the prior words and their clock limbs on active rows.
    (input.is_real = 1 → Word.isU64 input.cols.op_a_memory.prev_value ∧
      Word.isU64 input.cols.op_b_memory.prev_value ∧
      input.cols.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
      input.cols.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24)

/-- The Program-bus fetch message this reader pulls — the immutable-I-type form (same fetch
as `ITypeReader`; op_a is a source read, e.g. a Store's rs2). Defeq to the `eval` of the reader `main`'s
pull message. -/
def progMsgOf (input : Inputs (ZMod p)) : SP1Clean.Channels.ProgramMsg (ZMod p) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
   input.cols.op_a, #v[input.cols.op_b, 0, 0, 0], input.cols.op_c_imm,
   input.cols.op_a_0, 0, 1⟩

end SP1Clean.Readers.ITypeReaderImmutable

namespace SP1Clean.Readers.JTypeReader

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- JAL and AUIPC write `op_a` and supply both source operands as immediates. -/
structure Inputs (F : Type) where
  /-- Destination access witness and both immediate operands. -/
  cols : Circuits.Types.JTypeReader F
  is_real : F
  is_trusted : F
  clk_high : F
  clk_low : F
  pc : fields 3 F
  opcode : F
  wv0 : F
  wv1 : F
  wv2 : F
  wv3 : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract for the J-type adapter (op_a a destination write, op_b/op_c immediates). The four
`op_a_0` zeroing gates (`op_a_0 * wv_i = 0`, the `rd = x0 ⇒ write 0` rule), the Program-row-derived
`op_a_0` binary fact on trusted rows, and the op_a timestamp byte bounds (`is_real`-gated, access clock
`clk_low + 4`). No op_b/op_c register access (both are immediates). The register index bounds + value
`isU64` stay non-local (received facts; trace level).

The binary fact is intentionally conditional on `is_trusted = 1`: upstream SP1's `JTypeReader` does
not emit a standalone `op_a_0` boolean constraint. It obtains that fact from the Program interaction.
The trusted Core chips pass `is_trusted = is_real`; their own padding constraint pins `op_a_0 = 0`
when `is_real = 0`. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  (input.cols.op_a_0 * input.wv0 = 0 ∧ input.cols.op_a_0 * input.wv1 = 0 ∧
      input.cols.op_a_0 * input.wv2 = 0 ∧ input.cols.op_a_0 * input.wv3 = 0) ∧
    (input.is_trusted = 1 → input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1) ∧
    RegisterAccessCols.Spec ⟨input.cols.op_a_memory, input.is_real, input.clk_low + 4⟩ ∧
    -- The Program fetch supplies these decode bounds.
    (input.is_trusted = 1 → input.cols.op_a.val < 32 ∧
      input.pc[0].val < 2 ^ 16 ∧ input.pc[1].val < 2 ^ 16 ∧ input.pc[2].val < 2 ^ 16) ∧
    -- The Memory read bounds the prior word and its clock limbs on active rows.
    (input.is_real = 1 → Word.isU64 input.cols.op_a_memory.prev_value ∧
      input.cols.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24)

omit [Fact (2 ^ 17 < p)] in
/-- The destination-zero flag is boolean when the Program row marks this reader input trusted.
This accessor preserves the folded `Spec` boundary in composing-chip proofs. -/
theorem opA0_binary_of_spec (input : Inputs (ZMod p)) (spec : Spec input)
    (trusted : input.is_trusted = 1) :
    input.cols.op_a_0 = 0 ∨ input.cols.op_a_0 = 1 :=
  spec.2.1 trusted

/-- The Program-bus fetch message this reader pulls — the J/U form: both operands are
immediates (`op_b_imm`/`op_c_imm`, `Word`s), `imm_b = imm_c = 1`. Defeq to the `eval` of the reader
`main`'s pull message. -/
def progMsgOf (input : Inputs (ZMod p)) : SP1Clean.Channels.ProgramMsg (ZMod p) :=
  ⟨input.pc[0], input.pc[1], input.pc[2], input.opcode,
   input.cols.op_a, input.cols.op_b_imm, input.cols.op_c_imm,
   input.cols.op_a_0, 1, 1⟩

end SP1Clean.Readers.JTypeReader

namespace SP1Clean.Readers.CPUState

variable {p : ℕ} [Fact p.Prime]

/-- The enclosing chip chooses the successor PC and clock increment for this transition. -/
structure Inputs (F : Type) where
  /-- Current PC and clock limbs witnessed by the chip. -/
  cols : Circuits.Types.CPUState F
  /-- Three PC limbs to send to the successor, including any branch or jump target. -/
  next_pc : fields 3 F
  /-- Increment added to the low clock limb in the outgoing State message. -/
  clk_inc : F
  /-- Enables the clock bounds and both State messages. -/
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Semantic contract: the two clock byte-range bounds, **`is_real`-gated**. Soundness *derives* these
from the byte-bus pull `Guarantees` (`ByteRowSpec`); completeness *consumes* them to discharge the pulls.
The composing chip, which witnesses the `cols` block with a padding-safe clock, establishes them on real
rows. Cross-row execution is derived from the typed State ledger by ranked grounding. -/
def Spec (input : Inputs (ZMod p)) : Prop :=
  input.is_real = 1 →
    ((input.cols.clk_0_16 - 1) * (8 : ZMod p)⁻¹).val < 2 ^ 13 ∧ input.cols.clk_16_24.val < 2 ^ 8

/-- Ordinary instructions advance the PC by four and the clock by eight.
The enable expression can be a sum of selectors. -/
@[circuit_norm] def sequential {F : Type} [Add F] [OfNat F 4] [OfNat F 8]
    (cols : Circuits.Types.CPUState F) (enabled : F) : Inputs F :=
  ⟨cols, #v[cols.pc[0] + 4, cols.pc[1], cols.pc[2]], 8, enabled⟩

variable {R : Type} [Add R] [Mul R] [OfNat R 65536]

/-- The State pull recombines the two low clock limbs. The circuit uses this
same message over expressions and the decoder uses it over field values. -/
@[circuit_norm] def stateMsgOf (cols : Circuits.Types.CPUState R) : Channels.StateMsg R :=
  ⟨cols.clk_high, cols.clkLow, cols.pc[0], cols.pc[1], cols.pc[2]⟩

/-- The State push uses the supplied successor PC and increments the low clock.
The separate StateBump table handles normalization at limb boundaries. -/
@[circuit_norm] def nextStateMsgOf (cols : Circuits.Types.CPUState R) (pc : Vector R 3)
    (inc : R) : Channels.StateMsg R :=
  ⟨cols.clk_high, (stateMsgOf cols).clk_low + inc, pc[0], pc[1], pc[2]⟩

end SP1Clean.Readers.CPUState

namespace SP1Clean.Readers

-- The adapters use the same operand offsets, fetch selectors and word representation.
attribute [inherit_doc RegisterAccessTimestamp.Inputs.is_real]
  RegisterAccessCols.Inputs.is_real
attribute [inherit_doc RegisterAccessTimestamp.Inputs.clk_target]
  RegisterAccessCols.Inputs.clk_target
attribute [inherit_doc RTypeReader.Inputs.is_real]
  ALUTypeReader.Inputs.is_real ALUTypeReaderImmutable.Inputs.is_real ITypeReader.Inputs.is_real
  ITypeReaderImmutable.Inputs.is_real JTypeReader.Inputs.is_real
attribute [inherit_doc RTypeReader.Inputs.is_trusted]
  ALUTypeReader.Inputs.is_trusted ALUTypeReaderImmutable.Inputs.is_trusted
  ITypeReader.Inputs.is_trusted ITypeReaderImmutable.Inputs.is_trusted
  JTypeReader.Inputs.is_trusted
attribute [inherit_doc RTypeReader.Inputs.clk_high]
  ALUTypeReader.Inputs.clk_high ALUTypeReaderImmutable.Inputs.clk_high ITypeReader.Inputs.clk_high
  ITypeReaderImmutable.Inputs.clk_high JTypeReader.Inputs.clk_high
attribute [inherit_doc RTypeReader.Inputs.clk_low]
  ALUTypeReader.Inputs.clk_low ALUTypeReaderImmutable.Inputs.clk_low ITypeReader.Inputs.clk_low
  ITypeReaderImmutable.Inputs.clk_low JTypeReader.Inputs.clk_low
attribute [inherit_doc RTypeReader.Inputs.pc]
  ALUTypeReader.Inputs.pc ALUTypeReaderImmutable.Inputs.pc ITypeReader.Inputs.pc
  ITypeReaderImmutable.Inputs.pc JTypeReader.Inputs.pc
attribute [inherit_doc RTypeReader.Inputs.opcode]
  ALUTypeReader.Inputs.opcode ALUTypeReaderImmutable.Inputs.opcode ITypeReader.Inputs.opcode
  ITypeReaderImmutable.Inputs.opcode JTypeReader.Inputs.opcode
attribute [inherit_doc RTypeReader.Inputs.wv0]
  ALUTypeReader.Inputs.wv0 ITypeReader.Inputs.wv0 JTypeReader.Inputs.wv0
attribute [inherit_doc RTypeReader.Inputs.wv1]
  ALUTypeReader.Inputs.wv1 ITypeReader.Inputs.wv1 JTypeReader.Inputs.wv1
attribute [inherit_doc RTypeReader.Inputs.wv2]
  ALUTypeReader.Inputs.wv2 ITypeReader.Inputs.wv2 JTypeReader.Inputs.wv2
attribute [inherit_doc RTypeReader.Inputs.wv3]
  ALUTypeReader.Inputs.wv3 ITypeReader.Inputs.wv3 JTypeReader.Inputs.wv3
attribute [inherit_doc ALUTypeReader.Inputs.cols]
  ALUTypeReaderImmutable.Inputs.cols
attribute [inherit_doc ITypeReader.Inputs.cols]
  ITypeReaderImmutable.Inputs.cols

end SP1Clean.Readers
