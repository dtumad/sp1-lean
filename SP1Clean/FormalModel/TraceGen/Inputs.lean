module

public import SP1Clean.Math.WordEncoding
public import SP1Clean.FormalModel.TraceGen.Events
public import SP1Clean.Circuits.Types.CPUState
public import SP1Clean.Circuits.Types.RTypeReader
public import SP1Clean.Circuits.Types.ITypeReader
public import SP1Clean.Circuits.Types.ALUTypeReader
public import SP1Clean.Circuits.Types.JTypeReader
public import SP1Clean.Circuits.Types.MemoryAccess

/-! # Shared column builders for instruction events

Each instruction compiler assembles its active and padding rows in the chip's
`Complete` module. These builders supply the state, register and RAM blocks.
They follow the adapter `populate` functions in the pinned SP1 source.

- `cpuStateCols` ← `CPUState::populate` (`crates/core/machine/src/adapter/state.rs`): the clock
  split as `clk >>> 24` / `(clk >>> 16) % 256` / `clk % 2^16`, the pc as three u16 limbs;
- `registerAccessCols` ← `RegisterAccessCols::populate` + `RegisterAccessTimestamp::
  populate_timestamp` (`crates/core/machine/src/memory/consistency/trace.rs`): the previous value
  as four u16 limbs, then `prev_low` (the previous access clock, *zeroed* when it belongs to an
  earlier 24-bit window) and `diff_low_limb` (the low 16 bits of the difference to this access);
- `rTypeReaderCols` ← `RTypeReader::populate` (`crates/core/machine/src/adapter/register/
  r_type.rs`): the three indices, the three access blocks — `op_a` a **write** (whose
  `prev_value` is the displaced content), `op_b`/`op_c` **reads** (whose `prev_value` is the value
  read) — and the `op_a_0` flag;
- `iTypeReaderCols` / `aluTypeReaderCols` / `jTypeReaderCols` ← the sibling `populate`s in
  `i_type.rs` / `alu_type.rs` / `j_type.rs`: the same `op_a` write block throughout, with the
  `op_c` slot replaced by a committed immediate word (`ITypeReader`, `JTypeReader`) or by a word
  *plus* an access block selected by `imm_c` (`ALUTypeReader`), and with `op_b` dropped entirely
  in the J-type case.

These total functions require no field bound. The proofs in `TraceGen.Readers` use
the bound `2 ^ 24 < p` to interpret clock limbs. The comparison tests construct flat
cell lists independently in `SP1CleanTest/TraceGenTests/EventPopulate.lean`.
-/

public section

namespace SP1Clean.TraceGen

-- The builders are pure column arithmetic: they need no field bound at all (only `Readers.lean`,
-- which proves things *about* them, carries `Fact p.Prime` + `Fact (2 ^ 24 < p)`).
variable {p : ℕ}

/-! ## Column blocks -/

/-- SP1's `CPUState::populate`: the clock as `clk_high`/`clk_16_24`/`clk_0_16` and the program
counter as three u16 limbs. -/
@[expose] def cpuStateCols (clk pc : ℕ) : Circuits.Types.CPUState (ZMod p) where
  clk_high := ((clk >>> 24 : ℕ) : ZMod p)
  clk_16_24 := ((clk >>> 16 % 256 : ℕ) : ZMod p)
  clk_0_16 := ((clk % 2 ^ 16 : ℕ) : ZMod p)
  pc := #v[((pc % 2 ^ 16 : ℕ) : ZMod p), ((pc >>> 16 % 2 ^ 16 : ℕ) : ZMod p),
           ((pc >>> 32 % 2 ^ 16 : ℕ) : ZMod p)]

-- The projection lemmas below are deliberately **not** `@[simp]`: a built row is a large value,
-- and the whole point of stating the reader contracts over the folded builders is that no proof
-- ever normalizes one. Cite them explicitly where a projection really has to be taken.
lemma cpuStateCols_clk_high (clk pc : ℕ) :
    (cpuStateCols (p := p) clk pc).clk_high = ((clk >>> 24 : ℕ) : ZMod p) := rfl

lemma cpuStateCols_clk_16_24 (clk pc : ℕ) :
    (cpuStateCols (p := p) clk pc).clk_16_24 = ((clk >>> 16 % 256 : ℕ) : ZMod p) := rfl

lemma cpuStateCols_clk_0_16 (clk pc : ℕ) :
    (cpuStateCols (p := p) clk pc).clk_0_16 = ((clk % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma cpuStateCols_pc_zero (clk pc : ℕ) :
    (cpuStateCols (p := p) clk pc).pc[0] = ((pc % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma cpuStateCols_pc_one (clk pc : ℕ) :
    (cpuStateCols (p := p) clk pc).pc[1] = ((pc >>> 16 % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma cpuStateCols_pc_two (clk pc : ℕ) :
    (cpuStateCols (p := p) clk pc).pc[2] = ((pc >>> 32 % 2 ^ 16 : ℕ) : ZMod p) := rfl

/-- SP1's `populate_timestamp` previous-access clock: the previous access's low 24 bits when it
happened in the same 24-bit window as this access, and `0` otherwise (a cross-window previous
access is not comparable to this one, and the memory argument carries the window in `clk_high`
instead). -/
@[expose] def prevLowOf (prevTs currTs : ℕ) : ℕ :=
  if prevTs >>> 24 = currTs >>> 24 then prevTs % 2 ^ 24 else 0

/-- SP1's `populate_timestamp` low difference limb: the low 16 bits of `currTs - prevLow - 1`,
the strictly-positive gap between the previous access and this one. -/
@[expose] def diffLowOf (prevTs currTs : ℕ) : ℕ :=
  (currTs % 2 ^ 24 - prevLowOf prevTs currTs - 1) % 2 ^ 16

/-- SP1's `RegisterAccessCols::populate`: the previous value of the register as a committed word,
plus the previous-access timestamp block. `currTs` is the clock of *this* row's access to the
register (`clk + 4` for the `op_a` write, `clk + 3` / `clk + 2` for the `op_b` / `op_c` reads). -/
@[expose] def registerAccessCols (value prevTs currTs : ℕ) : Circuits.Types.RegisterAccessCols (ZMod p) where
  prev_value := Word.ofNat value
  access_timestamp :=
    { prev_low := ((prevLowOf prevTs currTs : ℕ) : ZMod p)
      diff_low_limb := ((diffLowOf prevTs currTs : ℕ) : ZMod p) }

lemma registerAccessCols_prev_value (value prevTs currTs : ℕ) :
    (registerAccessCols (p := p) value prevTs currTs).prev_value = Word.ofNat value := rfl

lemma registerAccessCols_prev_low (value prevTs currTs : ℕ) :
    (registerAccessCols (p := p) value prevTs currTs).access_timestamp.prev_low
      = ((prevLowOf prevTs currTs : ℕ) : ZMod p) := rfl

lemma registerAccessCols_diff_low_limb (value prevTs currTs : ℕ) :
    (registerAccessCols (p := p) value prevTs currTs).access_timestamp.diff_low_limb
      = ((diffLowOf prevTs currTs : ℕ) : ZMod p) := rfl

/-! ## The RAM access block

`MemoryAccessCols::populate` (same file as `RegisterAccessCols::populate`) differs from the
register block in exactly one way, and it is the interesting one: a RAM access commits **both**
halves of the previous timestamp (`prev_high` and `prev_low`) and a `compare_low` flag saying which
half the monotonicity argument compares, where a register access commits only `prev_low` and zeroes
it across a window boundary. That is why the memory family's event owes a bound on the clock and
the register families do not — the cross-window branch really does subtract high limbs. -/

/-- SP1's `populate_timestamp` comparison selector: `1` when the previous access happened in the
same 24-bit clock window as this one (so the *low* halves are compared), `0` when it did not (so
the *high* halves are). -/
@[expose] def memCompareLow (prevTs currTs : ℕ) : ℕ :=
  if prevTs >>> 24 = currTs >>> 24 then 1 else 0

/-- SP1's `populate_timestamp` gap `current_time_value - prev_time_value - 1`, at whichever of the
two comparison halves `memCompareLow` selects. Committed as the limb pair
`diff_low_limb + diff_high_limb · 2^16`. -/
@[expose] def memDiffOf (prevTs currTs : ℕ) : ℕ :=
  if prevTs >>> 24 = currTs >>> 24 then currTs % 2 ^ 24 - prevTs % 2 ^ 24 - 1
  else currTs >>> 24 - prevTs >>> 24 - 1

/-- SP1's `MemoryAccessCols::populate`: the cell's previous value as a committed word, the previous
access's two clock halves, the comparison selector, and the gap's two limbs. `currTs` is this row's
RAM access clock (`clk + 1`, `MemoryAccessPosition::Memory = 1`). -/
@[expose] def memoryAccessCols (value prevTs currTs : ℕ) : Circuits.Types.MemoryAccessCols (ZMod p) where
  prev_value := Word.ofNat value
  access_timestamp :=
    { prev_high := ((prevTs >>> 24 : ℕ) : ZMod p)
      prev_low := ((prevTs % 2 ^ 24 : ℕ) : ZMod p)
      compare_low := ((memCompareLow prevTs currTs : ℕ) : ZMod p)
      diff_low_limb := ((memDiffOf prevTs currTs % 2 ^ 16 : ℕ) : ZMod p)
      diff_high_limb := ((memDiffOf prevTs currTs / 2 ^ 16 : ℕ) : ZMod p) }

lemma memoryAccessCols_prev_value (value prevTs currTs : ℕ) :
    (memoryAccessCols (p := p) value prevTs currTs).prev_value = Word.ofNat value := rfl

lemma memoryAccessCols_prev_high (value prevTs currTs : ℕ) :
    (memoryAccessCols (p := p) value prevTs currTs).access_timestamp.prev_high
      = ((prevTs >>> 24 : ℕ) : ZMod p) := rfl

lemma memoryAccessCols_prev_low (value prevTs currTs : ℕ) :
    (memoryAccessCols (p := p) value prevTs currTs).access_timestamp.prev_low
      = ((prevTs % 2 ^ 24 : ℕ) : ZMod p) := rfl

lemma memoryAccessCols_compare_low (value prevTs currTs : ℕ) :
    (memoryAccessCols (p := p) value prevTs currTs).access_timestamp.compare_low
      = ((memCompareLow prevTs currTs : ℕ) : ZMod p) := rfl

lemma memoryAccessCols_diff_low_limb (value prevTs currTs : ℕ) :
    (memoryAccessCols (p := p) value prevTs currTs).access_timestamp.diff_low_limb
      = ((memDiffOf prevTs currTs % 2 ^ 16 : ℕ) : ZMod p) := rfl

lemma memoryAccessCols_diff_high_limb (value prevTs currTs : ℕ) :
    (memoryAccessCols (p := p) value prevTs currTs).access_timestamp.diff_high_limb
      = ((memDiffOf prevTs currTs / 2 ^ 16 : ℕ) : ZMod p) := rfl

/-- The all-zero RAM access block of a padding row. -/
@[expose] def zeroMemoryAccessCols : Circuits.Types.MemoryAccessCols (ZMod p) where
  prev_value := #v[0, 0, 0, 0]
  access_timestamp :=
    { prev_high := 0, prev_low := 0, compare_low := 0, diff_low_limb := 0, diff_high_limb := 0 }

/-- SP1's `RTypeReader::populate`: the three register indices, their access blocks at the
`MemoryAccessPosition` offsets `A = 4` / `B = 3` / `C = 2`, and the `rd = x0` flag. -/
@[expose] def rTypeReaderCols (e : RTypeEvent) : Circuits.Types.RTypeReader (ZMod p) where
  op_a := ((e.opA : ℕ) : ZMod p)
  op_a_memory := registerAccessCols e.prevA e.prevTsA (e.clk + 4)
  op_a_0 := if e.opA = 0 then 1 else 0
  op_b := ((e.opB : ℕ) : ZMod p)
  op_b_memory := registerAccessCols e.b e.prevTsB (e.clk + 3)
  op_c := ((e.opC : ℕ) : ZMod p)
  op_c_memory := registerAccessCols e.c e.prevTsC (e.clk + 2)

lemma rTypeReaderCols_op_a (e : RTypeEvent) :
    (rTypeReaderCols (p := p) e).op_a = ((e.opA : ℕ) : ZMod p) := rfl

lemma rTypeReaderCols_op_a_0 (e : RTypeEvent) :
    (rTypeReaderCols (p := p) e).op_a_0 = if e.opA = 0 then 1 else 0 := rfl

lemma rTypeReaderCols_op_a_memory (e : RTypeEvent) :
    (rTypeReaderCols (p := p) e).op_a_memory
      = registerAccessCols e.prevA e.prevTsA (e.clk + 4) := rfl

lemma rTypeReaderCols_op_b_memory (e : RTypeEvent) :
    (rTypeReaderCols (p := p) e).op_b_memory = registerAccessCols e.b e.prevTsB (e.clk + 3) := rfl

lemma rTypeReaderCols_op_c_memory (e : RTypeEvent) :
    (rTypeReaderCols (p := p) e).op_c_memory = registerAccessCols e.c e.prevTsC (e.clk + 2) := rfl

/-! ## The `ITypeReader` block -/

/-- SP1's `ITypeReader::populate`: the two register indices and their access blocks at the
`MemoryAccessPosition` offsets `A = 4` / `B = 3`, the `rd = x0` flag, and the decoded immediate as
a committed word (`self.op_c_imm = Word::from(record.op_c)`) — no `op_c` register access. -/
@[expose] def iTypeReaderCols (e : ITypeEvent) : Circuits.Types.ITypeReader (ZMod p) where
  op_a := ((e.opA : ℕ) : ZMod p)
  op_a_memory := registerAccessCols e.prevA e.prevTsA (e.clk + 4)
  op_a_0 := if e.opA = 0 then 1 else 0
  op_b := ((e.opB : ℕ) : ZMod p)
  op_b_memory := registerAccessCols e.b e.prevTsB (e.clk + 3)
  op_c_imm := Word.ofNat e.imm

lemma iTypeReaderCols_op_a (e : ITypeEvent) :
    (iTypeReaderCols (p := p) e).op_a = ((e.opA : ℕ) : ZMod p) := rfl

lemma iTypeReaderCols_op_a_0 (e : ITypeEvent) :
    (iTypeReaderCols (p := p) e).op_a_0 = if e.opA = 0 then 1 else 0 := rfl

lemma iTypeReaderCols_op_a_memory (e : ITypeEvent) :
    (iTypeReaderCols (p := p) e).op_a_memory
      = registerAccessCols e.prevA e.prevTsA (e.clk + 4) := rfl

lemma iTypeReaderCols_op_b_memory (e : ITypeEvent) :
    (iTypeReaderCols (p := p) e).op_b_memory = registerAccessCols e.b e.prevTsB (e.clk + 3) := rfl

lemma iTypeReaderCols_op_c_imm (e : ITypeEvent) :
    (iTypeReaderCols (p := p) e).op_c_imm = Word.ofNat e.imm := rfl

/-! ## The `ALUTypeReader` block -/

/-- SP1's `ALUTypeReader::populate` for the `op_c` slot — the one **row-dependent** block in this
file. On an immediate row (`imm_c = 1`) the populate copies the committed `op_c` word into
`prev_value` and zeroes both timestamp columns; on a register row it fills the block from the
`rs2` read record at `MemoryAccessPosition::C = 2`, exactly as the R-type adapter does. -/
@[expose] def aluTypeOpCCols (e : ALUTypeEvent) : Circuits.Types.RegisterAccessCols (ZMod p) :=
  if e.immC = 1 then
    { prev_value := Word.ofNat e.opC, access_timestamp := { prev_low := 0, diff_low_limb := 0 } }
  else registerAccessCols e.c e.prevTsC (e.clk + 2)

/-- On a register row the `op_c` block is the ordinary `rs2` read block, so every R-type lemma
about `registerAccessCols` applies to it verbatim. -/
lemma aluTypeOpCCols_of_reg {e : ALUTypeEvent} (h : e.immC = 0) :
    aluTypeOpCCols (p := p) e = registerAccessCols e.c e.prevTsC (e.clk + 2) := by
  rw [aluTypeOpCCols, ite_eq_right (by omega)]

/-- SP1's `ALUTypeReader::populate`: as the R-type block, but the `op_c` slot is the committed
word `Word::from(record.op_c)` plus the row-dependent access block above, and the row commits the
`imm_c` flag. -/
@[expose] def aluTypeReaderCols (e : ALUTypeEvent) : Circuits.Types.ALUTypeReader (ZMod p) where
  op_a := ((e.opA : ℕ) : ZMod p)
  op_a_memory := registerAccessCols e.prevA e.prevTsA (e.clk + 4)
  op_a_0 := if e.opA = 0 then 1 else 0
  op_b := ((e.opB : ℕ) : ZMod p)
  op_b_memory := registerAccessCols e.b e.prevTsB (e.clk + 3)
  op_c := Word.ofNat e.opC
  op_c_memory := aluTypeOpCCols e
  imm_c := ((e.immC : ℕ) : ZMod p)

lemma aluTypeReaderCols_op_a (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).op_a = ((e.opA : ℕ) : ZMod p) := rfl

lemma aluTypeReaderCols_op_a_0 (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).op_a_0 = if e.opA = 0 then 1 else 0 := rfl

lemma aluTypeReaderCols_op_a_memory (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).op_a_memory
      = registerAccessCols e.prevA e.prevTsA (e.clk + 4) := rfl

lemma aluTypeReaderCols_op_b_memory (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).op_b_memory
      = registerAccessCols e.b e.prevTsB (e.clk + 3) := rfl

lemma aluTypeReaderCols_op_c (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).op_c = Word.ofNat e.opC := rfl

lemma aluTypeReaderCols_op_c_memory (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).op_c_memory = aluTypeOpCCols e := rfl

lemma aluTypeReaderCols_imm_c (e : ALUTypeEvent) :
    (aluTypeReaderCols (p := p) e).imm_c = ((e.immC : ℕ) : ZMod p) := rfl

/-! ## The `JTypeReader` block -/

/-- SP1's `JTypeReader::populate`: the destination index, its write access block at
`MemoryAccessPosition::A = 4`, the `rd = x0` flag, and the two decoded immediates as committed
words — a J-type row makes no other register access. -/
@[expose] def jTypeReaderCols (e : JTypeEvent) : Circuits.Types.JTypeReader (ZMod p) where
  op_a := ((e.opA : ℕ) : ZMod p)
  op_a_memory := registerAccessCols e.prevA e.prevTsA (e.clk + 4)
  op_a_0 := if e.opA = 0 then 1 else 0
  op_b_imm := Word.ofNat e.immB
  op_c_imm := Word.ofNat e.immC

lemma jTypeReaderCols_op_a (e : JTypeEvent) :
    (jTypeReaderCols (p := p) e).op_a = ((e.opA : ℕ) : ZMod p) := rfl

lemma jTypeReaderCols_op_a_0 (e : JTypeEvent) :
    (jTypeReaderCols (p := p) e).op_a_0 = if e.opA = 0 then 1 else 0 := rfl

lemma jTypeReaderCols_op_a_memory (e : JTypeEvent) :
    (jTypeReaderCols (p := p) e).op_a_memory
      = registerAccessCols e.prevA e.prevTsA (e.clk + 4) := rfl

lemma jTypeReaderCols_op_b_imm (e : JTypeEvent) :
    (jTypeReaderCols (p := p) e).op_b_imm = Word.ofNat e.immB := rfl

/-! ## Padding

Disabled rows use zero state and register blocks. Individual encoders still
choose the opcode flags and arithmetic inputs required by their chip.
-/

/-- The all-zero register-access block of a padding row. -/
@[expose] def zeroAccessCols : Circuits.Types.RegisterAccessCols (ZMod p) where
  prev_value := #v[0, 0, 0, 0]
  access_timestamp := { prev_low := 0, diff_low_limb := 0 }

/-- The all-zero R-type adapter block of a padding row. -/
@[expose] def zeroRTypeReaderCols : Circuits.Types.RTypeReader (ZMod p) where
  op_a := 0
  op_a_memory := zeroAccessCols
  op_a_0 := 0
  op_b := 0
  op_b_memory := zeroAccessCols
  op_c := 0
  op_c_memory := zeroAccessCols

/-- The all-zero I-type adapter block of a padding row. -/
@[expose] def zeroITypeReaderCols : Circuits.Types.ITypeReader (ZMod p) where
  op_a := 0
  op_a_memory := zeroAccessCols
  op_a_0 := 0
  op_b := 0
  op_b_memory := zeroAccessCols
  op_c_imm := #v[0, 0, 0, 0]

/-- The all-zero ALU-type adapter block of a padding row. -/
@[expose] def zeroALUTypeReaderCols : Circuits.Types.ALUTypeReader (ZMod p) where
  op_a := 0
  op_a_memory := zeroAccessCols
  op_a_0 := 0
  op_b := 0
  op_b_memory := zeroAccessCols
  op_c := #v[0, 0, 0, 0]
  op_c_memory := zeroAccessCols
  imm_c := 0

/-- The all-zero J-type adapter block of a padding row. -/
@[expose] def zeroJTypeReaderCols : Circuits.Types.JTypeReader (ZMod p) where
  op_a := 0
  op_a_memory := zeroAccessCols
  op_a_0 := 0
  op_b_imm := #v[0, 0, 0, 0]
  op_c_imm := #v[0, 0, 0, 0]

/-- The all-zero `CPUState` block of a padding row. -/
@[expose] def zeroCPUStateCols : Circuits.Types.CPUState (ZMod p) where
  clk_high := 0
  clk_16_24 := 0
  clk_0_16 := 0
  pc := #v[0, 0, 0]

end SP1Clean.TraceGen
