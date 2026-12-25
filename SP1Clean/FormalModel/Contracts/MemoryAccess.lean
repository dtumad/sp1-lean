module

public import SP1Clean.Circuits.Types.MemoryAccess
public import SP1Clean.Circuits.Channels.BusMessages
public import Clean.Circuit.Subcircuit

/-! # Memory access at the RAM clock offset

A live load or store reads the previous word and advances its timestamp. The
low clock limb at the point of access is the instruction clock plus one.
-/

public section

open Clean

namespace SP1Clean.Readers.MemoryAccess

variable {p : ℕ} [Fact p.Prime]

/-- The previous-timestamp representative `compare_low · prev_low + (1 − compare_low) · prev_high`. -/
@[expose, reducible] def selPrev (ts : Circuits.Types.MemoryAccessTimestamp (ZMod p)) : ZMod p :=
  ts.compare_low * ts.prev_low + (1 - ts.compare_low) * ts.prev_high

/-- The current-timestamp representative `compare_low · (clk_low + 1) + (1 − compare_low) · clk_high`. -/
@[expose, reducible] def selCur (ts : Circuits.Types.MemoryAccessTimestamp (ZMod p)) (clk_high clk_low : ZMod p) : ZMod p :=
  ts.compare_low * (clk_low + 1) + (1 - ts.compare_low) * clk_high

/-- On a live access the selector chooses which timestamp limbs to compare.
Comparing the low limbs also requires equal high limbs. The gap minus one
fits in 24 bits, split into 16 low bits and 8 high bits. The previous word
and its low timestamp satisfy the bounds supplied by the Memory channel. -/
@[expose] def Spec (input : Inputs (ZMod p)) : Prop :=
  input.is_real = 1 →
    (input.mem.access_timestamp.compare_low = 0 ∨ input.mem.access_timestamp.compare_low = 1) ∧
    input.mem.access_timestamp.compare_low * (input.clk_high - input.mem.access_timestamp.prev_high) = 0 ∧
    selCur input.mem.access_timestamp input.clk_high input.clk_low - selPrev input.mem.access_timestamp - 1
      = input.mem.access_timestamp.diff_low_limb + input.mem.access_timestamp.diff_high_limb * 65536 ∧
    input.mem.access_timestamp.diff_low_limb.val < 2 ^ 16 ∧
    input.mem.access_timestamp.diff_high_limb.val < 2 ^ 8 ∧
    Word.isU64 input.mem.prev_value ∧
    input.mem.access_timestamp.prev_low.val < 2 ^ 24

/-- The caller enables the access with a bit and supplies a bounded new word
on a live row. The clock discipline covers the RAM offset of one. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) : Prop :=
  (input.is_real = 0 ∨ input.is_real = 1) ∧ (input.is_real = 1 → Word.isU64 input.new_value) ∧
    ClkDiscipline input.clk_low input.is_real

/-- The soundness assumption, lifted to ignore `ProverData`. -/
@[expose] def AssumptionsD (input : Inputs (ZMod p)) (_ : ProverData (ZMod p)) : Prop := Assumptions input

/-- The soundness spec, lifted to ignore the `unit` output and `ProverData`. -/
@[expose] def SpecD (input : Inputs (ZMod p)) (_ : unit (ZMod p)) (_ : ProverData (ZMod p)) : Prop := Spec input

/-- The completeness assumption (an assertion assumes both `Assumptions` and `Spec`). -/
@[expose] def ProverAssumptionsD (input : Inputs (ZMod p)) (_ : ProverData (ZMod p))
    (_ : ProverHint (ZMod p)) : Prop := Assumptions input ∧ Spec input

end SP1Clean.Readers.MemoryAccess
