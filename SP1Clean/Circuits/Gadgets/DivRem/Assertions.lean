module

public import SP1Clean.Circuits.Types.DivRem
public import Clean.Circuit.Basic

/-! # `DivRemChip` — the chip's own assertZero constraints (the `[E13…E367, op_a_0]` list).

The local circuit uses one list for the arithmetic and selector constraints of the pinned
SP1 `DivRemChip::eval` in `crates/core/machine/src/alu/divrem/mod.rs`. The carrier-generic
list is elaborated once and emitted by `assertZeros`; its field-valued instantiation is used
by the row proofs. -/

@[expose] public section

open Clean

namespace SP1Clean.DivRemChip

variable {p : ℕ} [Fact p.Prime]

variable {R : Type} [Add R] [Sub R] [Mul R] [Zero R] [One R] [OfNat R 65535] [OfNat R 65536]

/-- Operand and result extensions, signs and overflow (E13–E119). -/
def operandAsserts (cols : Columns R) : List R :=
  let signedWord := cols.is_divw + cols.is_remw
  let word := signedWord + cols.is_divuw + cols.is_remuw
  let wide := cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem
  let unsignedWord := cols.is_divuw + cols.is_remuw
  let signedOp := cols.is_div + cols.is_rem + cols.is_divw + cols.is_remw
  let notWord := 1 - word
  let bFill := cols.b_neg * word * 65535
  let cFill := cols.c_neg * word * 65535
  let quotFill := cols.quot_msb.msb * 65535
  let remFill := cols.rem_msb.msb * 65535
  let noOverflow := 1 - cols.is_overflow
  [ -- E13 · Activity and sign witnesses
    cols.is_real_not_word - cols.is_real * notWord,
    cols.b_msb.msb * signedOp - cols.b_neg,
    cols.rem_msb.msb * signedOp - cols.rem_neg,
    cols.c_msb.msb * signedOp - cols.c_neg,
    -- E20 · Source limbs
    cols.adapter.op_b_memory.prev_value[0] - cols.b[0],
    cols.adapter.op_c_memory.prev_value[0] - cols.c[0],
    cols.adapter.op_b_memory.prev_value[1] - cols.b[1],
    cols.adapter.op_c_memory.prev_value[1] - cols.c[1],
    cols.b[2] - (cols.adapter.op_b_memory.prev_value[2] * notWord + bFill),
    cols.c[2] - (cols.adapter.op_c_memory.prev_value[2] * notWord + cFill),
    cols.b[3] - (cols.adapter.op_b_memory.prev_value[3] * notWord + bFill),
    cols.c[3] - (cols.adapter.op_c_memory.prev_value[3] * notWord + cFill),
    -- E48 · Quotient extension
    cols.quotient_comp[0] - cols.quotient[0],
    cols.quotient_comp[1] - cols.quotient[1],
    unsignedWord * (cols.quotient_comp[2] - 0),
    signedWord * (cols.quotient_comp[2] - quotFill),
    word * (cols.quotient[2] - quotFill),
    wide * (cols.quotient_comp[2] - cols.quotient[2]),
    unsignedWord * (cols.quotient_comp[3] - 0),
    signedWord * (cols.quotient_comp[3] - quotFill),
    word * (cols.quotient[3] - quotFill),
    wide * (cols.quotient_comp[3] - cols.quotient[3]),
    -- E70 · Remainder extension
    cols.remainder_comp[0] - cols.remainder[0],
    cols.remainder_comp[1] - cols.remainder[1],
    unsignedWord * (cols.remainder_comp[2] - 0),
    signedWord * (cols.remainder_comp[2] - remFill),
    word * (cols.remainder[2] - remFill),
    wide * (cols.remainder_comp[2] - cols.remainder[2]),
    unsignedWord * (cols.remainder_comp[3] - 0),
    signedWord * (cols.remainder_comp[3] - remFill),
    word * (cols.remainder[3] - remFill),
    wide * (cols.remainder_comp[3] - cols.remainder[3]),
    -- E96 · Overflow and exceptional outputs
    cols.is_overflow - cols.is_overflow_b.is_diff_zero.result * cols.is_overflow_c.is_diff_zero.result * signedOp,
    cols.b_neg_not_overflow - cols.b_neg * noOverflow,
    cols.b_not_neg_not_overflow - (1 - cols.b_neg) * noOverflow,
    cols.is_overflow * (cols.quotient[0] - cols.b[0]),
    cols.is_overflow * (cols.remainder[0] - 0),
    cols.is_overflow * (cols.quotient[1] - cols.b[1]),
    cols.is_overflow * (cols.remainder[1] - 0),
    cols.is_overflow * (cols.quotient[2] - cols.b[2]),
    cols.is_overflow * (cols.remainder[2] - 0),
    cols.is_overflow * (cols.quotient[3] - cols.b[3]),
    cols.is_overflow * (cols.remainder[3] - 0) ]

/-- Eight carry equations, result selection, zero divisor and absolute values (E154–E288). -/
def divisionAsserts (cols : Columns R) : List R :=
  let remFill := cols.rem_neg * 65535
  let overflowGate := cols.is_overflow - 1
  let bFill := cols.b_neg * 65535
  let div := cols.is_divu + cols.is_div + cols.is_divw + cols.is_divuw
  let rem := cols.is_remu + cols.is_rem + cols.is_remw + cols.is_remuw
  let bSignGate := cols.b_neg - 1
  let cSignGate := cols.c_neg - 1
  let remSignGate := cols.rem_neg - 1
  [ -- E154 · Euclidean identity across all eight limbs
    overflowGate * (cols.b[0] -
        (cols.c_times_quotient[0] + cols.remainder_comp[0] - cols.carry[0] * (65536 : R))),
    overflowGate * (cols.b[1] -
        (cols.c_times_quotient[1] + cols.remainder_comp[1] - cols.carry[1] * (65536 : R) + cols.carry[0])),
    overflowGate * (cols.b[2] -
        (cols.c_times_quotient[2] + cols.remainder_comp[2] - cols.carry[2] * (65536 : R) + cols.carry[1])),
    overflowGate * (cols.b[3] -
        (cols.c_times_quotient[3] + cols.remainder_comp[3] - cols.carry[3] * (65536 : R) + cols.carry[2])),
    overflowGate * (bFill - (cols.c_times_quotient[4] + remFill - cols.carry[4] * (65536 : R) + cols.carry[3])),
    overflowGate * (bFill - (cols.c_times_quotient[5] + remFill - cols.carry[5] * (65536 : R) + cols.carry[4])),
    overflowGate * (bFill - (cols.c_times_quotient[6] + remFill - cols.carry[6] * (65536 : R) + cols.carry[5])),
    overflowGate * (bFill - (cols.c_times_quotient[7] + remFill - cols.carry[7] * (65536 : R) + cols.carry[6])),
    -- E184 · Result routing
    div * (cols.quotient[0] - cols.a[0]),
    rem * (cols.remainder[0] - cols.a[0]),
    div * (cols.quotient[1] - cols.a[1]),
    rem * (cols.remainder[1] - cols.a[1]),
    div * (cols.quotient[2] - cols.a[2]),
    rem * (cols.remainder[2] - cols.a[2]),
    div * (cols.quotient[3] - cols.a[3]),
    rem * (cols.remainder[3] - cols.a[3]),
    -- E225 · Remainder sign and division by zero
    cols.rem_neg * bSignGate,
    ((0 : R) + cols.remainder[0] + cols.remainder[1] + cols.remainder[2] + cols.remainder[3]) * ((1 - cols.rem_neg) * cols.b_neg),
    cols.is_c_0.result * (cols.quotient[0] - 65535),
    cols.is_c_0.result * (cols.quotient[1] - 65535),
    cols.is_c_0.result * (cols.quotient[2] - 65535),
    cols.is_c_0.result * (cols.quotient[3] - 65535),
    cols.is_c_0.result * (cols.remainder_comp[0] - cols.b[0]),
    cols.is_c_0.result * (cols.remainder_comp[1] - cols.b[1]),
    cols.is_c_0.result * (cols.remainder_comp[2] - cols.b[2]),
    cols.is_c_0.result * (cols.remainder_comp[3] - cols.b[3]),
    -- E247 · Absolute values
    cSignGate * (cols.c[0] - cols.abs_c[0]),
    remSignGate * (cols.remainder_comp[0] - cols.abs_remainder[0]),
    cSignGate * (cols.c[1] - cols.abs_c[1]),
    remSignGate * (cols.remainder_comp[1] - cols.abs_remainder[1]),
    cSignGate * (cols.c[2] - cols.abs_c[2]),
    remSignGate * (cols.remainder_comp[2] - cols.abs_remainder[2]),
    cSignGate * (cols.c[3] - cols.abs_c[3]),
    remSignGate * (cols.remainder_comp[3] - cols.abs_remainder[3]),
    -- E270 · Negation events
    cols.abs_c_alu_event * ((0 : R) - cols.c_neg_operation.value[0]),
    cols.abs_c_alu_event * ((0 : R) - cols.c_neg_operation.value[1]),
    cols.abs_c_alu_event * ((0 : R) - cols.c_neg_operation.value[2]),
    cols.abs_c_alu_event * ((0 : R) - cols.c_neg_operation.value[3]),
    cols.abs_rem_alu_event * ((0 : R) - cols.rem_neg_operation.value[0]),
    cols.abs_rem_alu_event * ((0 : R) - cols.rem_neg_operation.value[1]),
    cols.abs_rem_alu_event * ((0 : R) - cols.rem_neg_operation.value[2]),
    cols.abs_rem_alu_event * ((0 : R) - cols.rem_neg_operation.value[3]),
    cols.abs_c_alu_event - cols.c_neg * cols.is_real,
    cols.abs_rem_alu_event - cols.rem_neg * cols.is_real ]

/-- Remainder comparison, Boolean selectors and register routing (E299–E367 and op_a_0). -/
def checkAsserts (cols : Columns R) : List R :=
  let wide := cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem
  let bit (x : R) := x * (x - 1)
  let nonzero := 1 - cols.is_c_0.result
  [ -- E299 · Bound the absolute remainder
    cols.max_abs_c_or_1[0] - (cols.is_c_0.result * (1 : R) + nonzero * cols.abs_c[0]),
    cols.max_abs_c_or_1[1] - nonzero * cols.abs_c[1],
    cols.max_abs_c_or_1[2] - nonzero * cols.abs_c[2],
    cols.max_abs_c_or_1[3] - nonzero * cols.abs_c[3],
    nonzero * cols.is_real - cols.remainder_check_multiplicity,
    cols.remainder_check_multiplicity * (1 - cols.remainder_lt_operation.u16_compare_operation.bit),
    -- E309 · Carry bits
    bit cols.carry[0],
    bit cols.carry[1],
    bit cols.carry[2],
    bit cols.carry[3],
    bit cols.carry[4],
    bit cols.carry[5],
    bit cols.carry[6],
    bit cols.carry[7],
    -- E325 · Opcode selectors
    bit cols.is_div,
    bit cols.is_divu,
    bit cols.is_rem,
    bit cols.is_remu,
    bit cols.is_divw,
    bit cols.is_remw,
    bit cols.is_divuw,
    bit cols.is_remuw,
    -- E341 · Derived flags
    bit cols.is_overflow,
    bit cols.is_real_not_word,
    bit cols.b_neg,
    bit cols.b_neg_not_overflow,
    bit cols.b_not_neg_not_overflow,
    bit cols.rem_neg,
    bit cols.c_neg,
    bit cols.is_real,
    bit cols.abs_c_alu_event,
    bit cols.abs_rem_alu_event,
    -- E367 · One operation per row, including padding
    1 - (wide + cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw),
    cols.adapter.op_a_0 ]

/-- Arithmetic and selector gates emitted after the DivRem subcircuits.

**Generic over the carrier `R`** so the one chain serves both levels: the chip/`DivRemCore` `main`s
emit it at `R = Expression (ZMod p)` (the constraint expressions), while the `DivRemCore.CoreSpec`
raw bundle (`OwnAssertsHold`) states the same list at `R = ZMod p` (the evaluated row). The
`DivRemCore.ownAsserts_map_eval` transport lemma connects the two instantiations. -/
def ownAsserts (cols : Columns R) : List R :=
  (operandAsserts cols ++ divisionAsserts cols) ++ checkAsserts cols

/-- `E355`, the chip selector's boolean gate, is part of the pure DivRem own-assertion list. -/
theorem isReal_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_real * (cols.is_real - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_div` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isDiv_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_div * (cols.is_div - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_divu` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isDivu_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_divu * (cols.is_divu - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_rem` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isRem_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_rem * (cols.is_rem - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_remu` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isRemu_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_remu * (cols.is_remu - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_divw` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isDivw_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_divw * (cols.is_divw - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_remw` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isRemw_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_remw * (cols.is_remw - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_divuw` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isDivuw_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_divuw * (cols.is_divuw - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The `is_remuw` selector's boolean gate is part of the pure DivRem own-assertion list. -/
theorem isRemuw_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_remuw * (cols.is_remuw - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- `E343`, the `is_real_not_word` scalar's boolean gate, is part of the pure DivRem own-assertion
list (the upper-Mul gate's binariness lever). -/
theorem isRealNotWord_gate_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.is_real_not_word * (cols.is_real_not_word - 1) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- `E367`, the eight-flag one-hot sum, is part of the pure DivRem own-assertion list. -/
theorem flagsSum_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    (1 : Expression (ZMod p)) - (cols.is_divu + cols.is_remu + cols.is_div + cols.is_rem +
      cols.is_divw + cols.is_remw + cols.is_divuw + cols.is_remuw) ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

/-- The physical non-`x0` routing assertion is the final entry of the pure DivRem own-assertion
list.  Keeping this membership folded lets whole-chip grounding recover the route without
unfolding the arithmetic evidence contract. -/
theorem opA0_mem_ownAsserts (cols : Var Columns (ZMod p)) :
    cols.adapter.op_a_0 ∈ ownAsserts cols := by
  refine List.mem_append_right (operandAsserts cols ++ divisionAsserts cols) ?_
  simp [checkAsserts]

end SP1Clean.DivRemChip
