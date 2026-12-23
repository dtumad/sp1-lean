module

public import SP1Clean.Circuits.Types.DivRem
public import SP1Clean.FormalModel.Contracts.RegisterInputs
public import SP1Clean.Semantics.Specs.DivRem

/-! # DivRem row contract

The row ties register accesses to the eight division and remainder cases.
-/

@[expose] public section

namespace SP1Clean.DivRemChip

section

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Public chip contract: reader/bus-facing row plumbing plus the stable semantic `DivRemContract.RowSpec`.
The latter gives names to the binary real-row gate, unique committed case, and eight independently
verifiable RV64 results. Division by zero and signed overflow are specified by the RV64 functions
themselves; they are not hidden side assumptions. -/
def Spec (input : Inputs (ZMod p)) (cols : DivRemChip.Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Readers.RTypeReader.Spec
    { cols := cols.adapter, is_real := input.is_real, is_trusted := input.is_real,
      clk_high := cols.state.clk_high,
      clk_low := cols.state.clkLow,
      pc := cols.state.pc,
      opcode := DivRemContract.encodedOpcode cols,
      wv0 := cols.a[0], wv1 := cols.a[1], wv2 := cols.a[2], wv3 := cols.a[3] } ∧
  DivRemContract.RowSpec input.is_real input.op_b_val input.op_c_val cols.a cols

end

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- The input register values are bounded 64-bit words. -/
def Assumptions (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val

/-- Prover-side row well-formedness: the register-read `isU64`s, the `is_real` binary selector, the
seven supplied opcode selectors (each flag binary, the sum `= 1` **unconditionally** — E367 is ungated,
and SP1's padding rows carry `is_divu = 1`), the **padding pin** (an `is_real = 0` row is exactly
SP1's "0 divided by 1" template: zero `b` read, `c` read `= Word(1)`, the `is_divu` flag — this is
what makes the ungated lower glue and the flag-gated shape asserts dischargeable off-gate),
`op_a_0 = 0`, the CPUState clock bounds, and the three register-access timestamp `Spec`s (mirrors
`MulChip.ProverAssumptions` — R-type, no immediate machinery). Lives in `Defs` (not `Formal`) so the
`Completeness/` split files can import it without a cycle. -/
def ProverAssumptions (input : Inputs (ZMod p)) (_data : ProverData (ZMod p))
    (_hint : ProverHint (ZMod p)) : Prop :=
  let f := selectorFlags input.selectors
  Word.isU64 input.op_b_val ∧ Word.isU64 input.op_c_val ∧
  -- (W11 memory flip) the op_a (`rd`) read-prior pull's `prev_value` is `isU64` on real rows — the
  -- `RTypeReader`'s completeness needs the memory trio (op_a/op_b/op_c reads `isU64`) to emit its pulls;
  -- op_b/op_c come from the two operand `isU64`s above, op_a from this (mirrors `MulChip.ProverAssumptions`).
  (input.is_real = 1 → Word.isU64 input.adapter.op_a_memory.prev_value) ∧
  (input.is_real = 0 ∨ input.is_real = 1) ∧
  (f[0] = 0 ∨ f[0] = 1) ∧ (f[1] = 0 ∨ f[1] = 1) ∧ (f[2] = 0 ∨ f[2] = 1) ∧ (f[3] = 0 ∨ f[3] = 1) ∧
  (f[4] = 0 ∨ f[4] = 1) ∧ (f[5] = 0 ∨ f[5] = 1) ∧ (f[6] = 0 ∨ f[6] = 1) ∧ (f[7] = 0 ∨ f[7] = 1) ∧
  -- (the one-hot sum `Σ f = 1` used to be assumed here; since `is_divu` became a derived slot it is
  -- an identity, `selectorFlags_sum_eq_one`, so assuming it would only weaken this contract)
  (input.is_real = 0 →
    input.op_b_val = #v[0, 0, 0, 0] ∧ input.op_c_val = #v[1, 0, 0, 0] ∧
    f = #v[0, 1, 0, 0, 0, 0, 0, 0]) ∧
  Readers.RTypeReader.WitnessAccess input.state input.adapter input.is_real

end SP1Clean.DivRemChip
