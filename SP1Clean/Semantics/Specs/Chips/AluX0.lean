module

public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.ALUTypeReader
import Clean.Utils.Tactics.ProvableStructDeriving
public import SP1Clean.FormalModel.Contracts.Readers

/-! # AluX0 row and contract

ALU instructions targeting x0 check the register reads and discard the result.
-/

public section

open Clean

namespace SP1Clean.AluX0Chip

/-- The threaded reader column blocks + the committed `opcode`/`is_real`. `state`/`adapter` are the
committed CPUState / ALU-type-adapter columns; `opcode` is the dynamic ALU opcode (range-checked `< 29`),
`is_real` the padding gate. Nothing is witnessed — every field is a threaded input. -/
structure Inputs (F : Type) where
  state : Circuits.Types.CPUState F
  adapter : Circuits.Types.ALUTypeReader F
  opcode : F
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

/-- Native AluX0-chip row in Rust field order, using shared native column blocks. -/
structure Columns (F : Type) where
  /-- The instruction clock and program counter before the step. -/
  state : Circuits.Types.CPUState F
  /-- Operand accesses of an ALU instruction targeting x0. -/
  adapter : Circuits.Types.ALUTypeReader F
  /-- Opcode of the ALU instruction whose result is discarded. -/
  opcode : F
  /-- Enables this instruction on an active row. Padding uses zero. -/
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Columns

attribute [inherit_doc Columns.adapter] Inputs.adapter
attribute [inherit_doc Columns.is_real] Inputs.is_real
attribute [inherit_doc Columns.opcode] Inputs.opcode
attribute [inherit_doc Columns.state] Inputs.state

theorem eval_inputs {F : Type} [FiniteField F]
    (env : Environment F) (input : Inputs (Expression F)) :
    Eval.eval env input =
      ({ state := Eval.eval env input.state, adapter := Eval.eval env input.adapter,
         opcode := Eval.eval env input.opcode, is_real := Eval.eval env input.is_real } :
        Inputs F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

theorem eval_columns {F : Type} [FiniteField F]
    (env : Environment F) (cols : Columns (Expression F)) :
    Eval.eval env cols =
      ({ state := Eval.eval env cols.state, adapter := Eval.eval env cols.adapter,
         opcode := Eval.eval env cols.opcode, is_real := Eval.eval env cols.is_real } :
        Columns F) := by
  rw [ProvableStruct.Clean.eval_eq_eval]; rfl

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The umbrella `is_real` selector (a single column for `AluX0`, vs `LoadX0`'s seven-flag sum). -/
@[expose, reducible] def isReal (input : Inputs (ZMod p)) : ZMod p := input.is_real

/-- The committed ALU opcode fed to the reader's Program bus (a single dynamic column). -/
@[expose, reducible] def opcodeVal (input : Inputs (ZMod p)) : ZMod p := input.opcode

/-- Semantic contract, composed from the sub-circuit `Spec`s. The `ALUTypeReaderImmutable` adapter facts
(op_a/op_b/op_c reads + the `op_a_0` read-zeroing — the discarded write), the `is_real`-binary fact, and the
two `op_a_0` forcing gates (which pin `op_a = x0` on real rows). The CPUState advance is threaded but, like
`LoadX0`, not surfaced in the contract (the Sail bridge derives the `pc + 4` step itself). -/
@[expose] def Spec (input : Inputs (ZMod p)) (_cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.ALUTypeReaderImmutable.Spec
    ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
      input.state.pc, opcodeVal input⟩ ∧
  (isReal input = 0 ∨ isReal input = 1) ∧
  isReal input * (input.adapter.op_a_0 - 1) = 0 ∧
  (isReal input - 1) * input.adapter.op_a_0 = 0 ∧
  (isReal input = 1 → input.opcode.val < 29)

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- Verifier-side `Assumptions` — trivial. `AluX0` discards its result, so there are no operand
well-formedness obligations; `is_real` binary and the reader contract are derived in soundness from the
in-circuit gates. -/
@[expose] def Assumptions (_ : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := True

/-- Honest prover-side row well-formedness: `is_real` binary, the two `op_a_0` forcing gates, the
CPUState clock bounds + the immutable-ALU-reader contract, and the dynamic opcode in ALU range
(`opcode < 29`, the LTU byte pull's witness — the honest prover only emits real ALU opcodes). -/
@[expose] def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop :=
  (isReal input = 0 ∨ isReal input = 1) ∧
  isReal input * (input.adapter.op_a_0 - 1) = 0 ∧
  (isReal input - 1) * input.adapter.op_a_0 = 0 ∧
  Readers.CPUState.Spec
    (Readers.CPUState.sequential input.state (isReal input)) ∧
  Readers.ALUTypeReaderImmutable.Spec
    ⟨input.adapter, isReal input, isReal input, input.state.clk_high, input.state.clkLow,
      input.state.pc, opcodeVal input⟩ ∧
  (isReal input = 1 → input.opcode.val < 29)

end SP1Clean.AluX0Chip
