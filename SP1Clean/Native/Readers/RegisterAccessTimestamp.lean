module

public import SP1Clean.FormalModel.Contracts.Readers
import SP1Clean.Math.Word
public import SP1Clean.Circuits.Channels.ByteTable
public import SP1Clean.Circuits.Channels.Channels
import SP1Clean.Circuits.Types.RTypeReader
public import Clean.Circuit.Basic
public import Clean.Circuit.Subcircuit
public import Clean.Circuit.Channel
import Clean.Utils.Tactics.ProvableStructDeriving
public import Clean.Gadgets.Boolean

/-! # Timestamp bounds for one register access

The chip supplies `prev_low` and `diff_low_limb`. The target clock is the low
instruction clock plus the offset of this operand. For an active access the two
Byte pulls check the 16-bit low difference and the 8-bit high difference derived
from `clk_target - prev_low - 1`. See `crates/core/machine/src/air/memory.rs`.

The `FormalAssertion` proves these field bounds. Establishing the order of
successive accesses also requires the clock bounds and the Memory ledger.
-/

public section

open Clean

namespace SP1Clean.Readers.RegisterAccessTimestamp

open Circuit
open SP1Clean.Channels (byteChannel)

variable {p : ℕ} [Fact p.Prime]

/-- The `cols` block (`prev_low`, `diff_low_limb`) is an **input** (the composing chip witnesses it);
`main` witnesses nothing and imposes the two `is_real`-gated byte checks over `input.cols.*`: a 16-bit
`Range` on `diff_low_limb` and a `U8Range` (`< 256`) on the scaled high part `(clk_target - prev_low - 1 -
diff) * 65536⁻¹`. Each is a `byteChannel.pullIf` (mult `-is_real`, **raw** value — `toRaw`),
handing soundness the `ByteRowSpec` guarantee on real rows; on padding (`mult = 0`) it owes nothing. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  let cols := input.cols
  -- Local, shallow `is_real` boolean gate (faithful — SP1's `eval_register_access_*` `assert_bool`);
  -- kept inline (`assertZero`, not `=== 0`) so it is visible to `ConstraintsHold.Shallow`, discharging the
  -- off-gate byte-pull `Requirements` without keeping `byteChannel` in `channelsWithRequirements`.
  assertZero (input.is_real * (input.is_real - 1))
  byteChannel.pullIf input.is_real
    (⟨6, cols.diff_low_limb, Expression.const ((16 : ℕ) : ZMod p), 0⟩ :
      ByteRow (Expression (ZMod p)))
  byteChannel.pullIf input.is_real
    (⟨3, 0, (input.clk_target - cols.prev_low - 1 - cols.diff_low_limb) *
      (65536 : ZMod p)⁻¹, 0⟩ : ByteRow (Expression (ZMod p)))

instance elaborated : ElaboratedCircuit (ZMod p) Inputs unit main := by
  elaborate_circuit_with {
    -- The two timestamp byte checks are gated receives (mult `-is_real`). They derive `ByteRowSpec`
    -- on real rows. Their off-gate obligations are discharged from the inline boolean assertion, so
    -- this elaborated circuit advertises the guarantee channel only; the formal assertion below has
    -- an empty requirements list.
    channelsWithGuarantees := [byteChannel.toRaw]
  }

-- Expose the declared channel list + `localLength` as `@[circuit_norm]` rfl-lemmas so the composing
-- `RegisterAccessCols` reader's `channelsLawful` / `circuit_proof_start` is discharged automatically.
-- (`channelsWithRequirements` now lives on `circuit` below; Clean's generic `channelsWithRequirements_def`
-- reduces it, so no per-reader rfl-lemma is needed.)
@[circuit_norm] lemma channelsWithGuarantees_eq :
    ((elaborated (p := p)).channelsWithGuarantees
      : List (RawChannel (ZMod p))) = [byteChannel.toRaw] := rfl
@[circuit_norm] lemma localLength_eq (x : Var Inputs (ZMod p)) :
    (elaborated (p := p)).localLength x = 0 := rfl


/-- `is_real` is binary — the precondition for the genuinely `is_real`-gated byte receives.
Discharged by the chip's gate. -/
@[expose] def Assumptions (input : Inputs (ZMod p)) : Prop := input.is_real = 0 ∨ input.is_real = 1

variable [Fact (2 ^ 17 < p)]

theorem soundness : FormalAssertion.Soundness (ZMod p) main Assumptions Spec := by
  -- `Spec` = the two byte bounds (`is_real`-gated), derived from the gated-receive guarantees (which fire
  -- at `mult = -1`, i.e. `is_real = 1`); a receive owes no padding requirement at all.
  circuit_proof_start
  simp only [circuit_norm, byteChannel] at h_holds ⊢
  -- The two trailing conjuncts are the byte pulls' own `Requirements`: each fires only
  -- at an off-gate multiplicity (`-is_real ∉ {0,-1}`), impossible under the binary `Assumptions` — vacuous.
  refine ⟨fun hr1 => ?_, h_assumptions⟩
  exact ⟨(byteRowSpec_u16 _).mp (by rw [Nat.cast_ofNat]; exact h_holds.2.1 hr1),
    ((byteRowSpec_u8range_pair _ _).mp (h_holds.2.2 hr1)).1⟩

theorem completeness : FormalAssertion.Completeness (ZMod p) main Assumptions Spec := by
  -- The two byte pulls' completeness obligation (their `ByteRowSpec` guarantee) only fires on real rows
  -- (`-is_real = -1`); there the `Spec` byte bounds supply it.
  circuit_proof_start
  simp only [circuit_norm, byteChannel]
  refine ⟨?_, ?_, ?_⟩
  · rcases h_assumptions with h | h <;> simp only [h, sub_self, mul_zero, zero_mul]
  · intro hneg
    simpa only [Nat.cast_ofNat] using (byteRowSpec_u16 _).mpr (h_spec hneg).1
  · intro hneg
    exact (byteRowSpec_u8range_pair _ _).mpr
      ⟨(h_spec hneg).2, by rw [ZMod.val_zero]; norm_num⟩

/-- The inner timestamp reader as a Clean `FormalAssertion`: takes the chip-owned `cols` block plus
`is_real`/`clk_target`, imposes the two `is_real`-gated byte checks, with `Spec` the two byte bounds. -/
@[expose] def circuit : FormalAssertion (ZMod p) Inputs :=
  -- The local selector check discharges the off-gate Byte requirements.
  { main, elaborated,
    Assumptions := Assumptions, Spec := Spec,
    soundness := soundness, completeness := completeness,
    channelsWithRequirements := [],
    requirementsChannelsLawful := by
      simp only [circuit_norm, seval, main, ← IsBool.iff_mul_sub_one, IsBool]
      tauto }

-- This leaf reader emits only on `byteChannel`, so its interactions are empty on the Memory/Program
-- channels — the bottom-up base case that lets `RegisterAccessCols`/`RTypeReader` drop this sub-reader's
-- contribution when computing their own `interactionsWith memory/program`. Stated in `circuit.main` form
-- (the shape `Channels.interactionsWith_subcircuit_formal` leaves when a parent composes this reader).
@[circuit_norm] lemma interactionsWith_memory_eq (input : Var Inputs (ZMod p)) (n : ℕ) :
    Operations.interactionsWith (SP1Clean.Channels.memoryChannel (p := p)).toRaw
      (circuit.main input n).2 = [] := by
  simp [circuit_norm, circuit, elaborated, main]

@[circuit_norm] lemma interactionsWith_program_eq (input : Var Inputs (ZMod p)) (n : ℕ) :
    Operations.interactionsWith (SP1Clean.Channels.programChannel (p := p)).toRaw
      (circuit.main input n).2 = [] := by
  simp [circuit_norm, circuit, elaborated, main]

@[circuit_norm] lemma circuit_localLength (x : Var Inputs (ZMod p)) :
    circuit.localLength x = 0 := rfl

end SP1Clean.Readers.RegisterAccessTimestamp
