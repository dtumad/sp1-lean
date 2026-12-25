module

public import SP1Clean.Proofs.Chips.ShiftLeftChip.Defs
import SP1Clean.Proofs.Chips.ShiftLeftChip.Soundness.Row
import SP1Clean.Proofs.Chips.ShiftLeftChip.Core
meta import SP1Clean.Proofs.CircuitProofStart
import SP1Clean.Native.Readers.RegisterWrite
public import SP1Clean.Semantics.ISA.RV64

/-! # SLL soundness

The shared core supplies the register bound and the lookup widths. The opcode
proof assembles the selected limbs into the RV64 result. -/

public section

open Clean

namespace SP1Clean.ShiftLeftChip.SoundSll

open Circuit
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
attribute [local instance] SP1Clean.neZero_of_limb_bound

/-- `RV64.sll` as a shift by the low six bits of the shift source. Lifted to a top-level lemma so the
`BitVec`/`2 ^ 64` reduction is kernel-checked once here rather than inline in `soundness` — avoids the
`2 ^ N` deep-recursion landmine (see `docs/agents/proof-patterns.md`). -/
lemma sll_rv64_eq (c b : BitVec 64) : RV64.sll c b = b <<< (c.toNat % 64) := by
  simp only [RV64.sll]; rw [BitVec.shiftLeft_eq']; congr 1

/-- The `sll` conjunct of `ShiftLeftChip.Spec`, as a standalone single-conjunct spec. -/
@[expose] def Spec (input : Inputs (ZMod p)) (cols : Columns (ZMod p)) (_ : ProverData (ZMod p)) : Prop :=
  input.is_real = 1 →
    (cols.is_sll = 1 →
      Word.toBitVec64 cols.a = RV64.sll (Word.toBitVec64 input.op_c_val) (Word.toBitVec64 input.op_b_val))

/-- Soundness of the `sll` conjunct. -/
theorem soundness : GeneralFormalCircuit.Soundness (ZMod p) main Assumptions Spec := by
  circuit_proof_start_early_struct
  -- `op_b_val`/`op_c_val` are reducible projections of the physical ALU read-backs.
  simp only [Inputs.op_b_val, Inputs.op_c_val, Inputs.is_real] at h_assumptions ⊢
  obtain ⟨h_cpu, hmsb, -, -, _hE2, _hE4, -, h_core,
    hbyte1, hbyte2, hbyte3, hbyte4, hbyte5, hbyte6, hbyte7, hbyte8, hbyte9⟩ := h_holds
  have h_core' := h_core trivial
  simp only [ShiftLeftCore.circuit, circuit_norm] at h_core'
  have rangeProof := CoreSpec.result_isU64 h_core'
  have shiftPower := CoreSpec.shiftPower h_core'
  simp only [ShiftBounds.withinLimb, Vector.getElem_mapRange, circuit_norm] at rangeProof shiftPower
  have a_isU64 := fun active =>
    rangeProof hmsb _hE4 active (hbyte2 active) (hbyte3 active) (hbyte4 active) (hbyte5 active)
      (hbyte6 active) (hbyte7 active) (hbyte8 active)
  clear rangeProof
  simp only [ShiftLeftChip.CoreSpec, Vector.getElem_mapRange, circuit_norm] at h_core'
  obtain ⟨-, -, -, -, hcb4b, hcb5b,
    hsu0sel, -, hsu1sel, -, hsu2sel, -, hsu3sel, -, hsusum, -, -, -,
    hsplit0, hsplit1, hsplit2, hsplit3, hreass0, hreass1, hreass2, hreass3,
    hp00, hp01, hp02, hp03, hp10, hp11, hp12, hp13,
    hp20, hp21, hp22, hp23, hp30, hp31, hp32, hp33, -⟩ := h_core'
  obtain ⟨S, hSle, hv0123val, h_inner, hwidth_hl, hwidth_ll⟩ := shiftPower
  -- CPU clock bounds discharge the read-back and write guarantees. All children use the
  -- same activity expression, the sum of the explicit opcode selectors.
  have h_clk : Readers.ClkDiscipline (input_state_clk_0_16 + input_state_clk_16_24 * 65536)
      (input_isSll + input_isSllw) :=
    Readers.ClkDiscipline.of_cpuState_spec (h_cpu (bool_of_mul_pred _hE2))
  refine ⟨fun hreal => ?_, ?_⟩
  · intro hsll
    -- Read both parts of the source limbs at the widths fixed by the shift power.
    have hll0 := byteRowSpec_range_val (hbyte2 hreal)
    have hhl0 := byteRowSpec_range_val (hbyte3 hreal)
    have hll1 := byteRowSpec_range_val (hbyte4 hreal)
    have hhl1 := byteRowSpec_range_val (hbyte5 hreal)
    have hll2 := byteRowSpec_range_val (hbyte6 hreal)
    have hhl2 := byteRowSpec_range_val (hbyte7 hreal)
    have hll3 := byteRowSpec_range_val (hbyte8 hreal)
    have hhl3 := byteRowSpec_range_val (hbyte9 hreal)
    rw [hwidth_ll] at hll0 hll1 hll2 hll3
    rw [hwidth_hl] at hhl0 hhl1 hhl2 hhl3
    have h_diff : ((input_adapter_op_c_memory_prev_value[0] - (env.get (i₀+4) + env.get (i₀+4+1)*2 + env.get (i₀+4+2)*4
        + env.get (i₀+4+3)*8 + env.get (i₀+4+4)*16 + env.get (i₀+4+5)*32)) * (64:ZMod p)⁻¹).val < 1024 := by
      have hb := hbyte1 hreal
      have hbd := (byteRowSpec_range (n := 10) _ (by decide)).mp hb
      rw [show (2:ℕ)^10 = 1024 from by norm_num] at hbd
      convert hbd using 3
      ring
    -- Bit-split decompositions, `limb_result` reassembly, and the `is_sll`-collapsed placements.
    have hb0dec : input_adapter_op_b_memory_prev_value[0] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit0
    have hb1dec : input_adapter_op_b_memory_prev_value[1] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+1) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+1) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit1
    have hb2dec : input_adapter_op_b_memory_prev_value[2] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+2) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+2) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit2
    have hb3dec : input_adapter_op_b_memory_prev_value[3] * env.get (i₀+4+6+2)
        = env.get (i₀+4+6+3+4+4+3) * ((65536:ℕ):ZMod p) + env.get (i₀+4+6+3+4+3) * env.get (i₀+4+6+2) := by
      push_cast; linear_combination hsplit3
    have hlr0 : env.get (i₀+4+6+3+4+4+4) = env.get (i₀+4+6+3+4) * env.get (i₀+4+6+2) := by
      linear_combination hreass0
    have hlr1 : env.get (i₀+4+6+3+4+4+4+1) = env.get (i₀+4+6+3+4+1) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4) := by
      linear_combination hreass1
    have hlr2 : env.get (i₀+4+6+3+4+4+4+2) = env.get (i₀+4+6+3+4+2) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4+1) := by
      linear_combination hreass2
    have hlr3 : env.get (i₀+4+6+3+4+4+4+3) = env.get (i₀+4+6+3+4+3) * env.get (i₀+4+6+2) + env.get (i₀+4+6+3+4+4+2) := by
      linear_combination hreass3
    rw [hsll, one_mul] at hp00 hp01 hp02 hp03 hp10 hp11 hp12 hp13 hp20 hp21 hp22 hp23 hp30 hp31 hp32 hp33
    -- Selector facts (one-hot, `is_sll`-substituted byte-shift = `cb4 + 2·cb5`).
    have hs0sel : env.get (i₀+4+6+3) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 0) = 0 := by
      rw [hsll] at hsu0sel; linear_combination hsu0sel
    have hs1sel : env.get (i₀+4+6+3+1) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 1) = 0 := by
      rw [hsll] at hsu1sel; linear_combination hsu1sel
    have hs2sel : env.get (i₀+4+6+3+2) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 2) = 0 := by
      rw [hsll] at hsu2sel; linear_combination hsu2sel
    have hs3sel : env.get (i₀+4+6+3+3) * (env.get (i₀+4+4) + env.get (i₀+4+5)*2 - 3) = 0 := by
      rw [hsll] at hsu3sel; linear_combination hsu3sel
    have hssum : env.get (i₀+4+6+3) + env.get (i₀+4+6+3+1) + env.get (i₀+4+6+3+2) + env.get (i₀+4+6+3+3) = 1 := by
      rw [hreal, one_mul] at hsusum
      exact sub_eq_zero.mp hsusum
    -- Reduce the goal and apply the native assembly.
    have hLHS : (Vector.mapRange 4 fun i => env.get (i₀ + i))
        = (#v[env.get i₀, env.get (i₀+1), env.get (i₀+2), env.get (i₀+3)] : Word (ZMod p)) := by
      apply Vector.ext; intro i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      interval_cases i <;> rfl
    rw [hLHS, sll_rv64_eq, Word.toBitVec64_toNat_mod64, ← Word.eta input_adapter_op_b_memory_prev_value]
    exact ShiftLeftCore.sll_assembly S hSle (2^S) (2^(16-S))
      (by rw [← pow_add, Nat.add_sub_cancel' (show S ≤ 16 by omega)]; norm_num) (by positivity) rfl rfl
      hv0123val h_inner (bool_of_mul_pred hcb4b) (bool_of_mul_pred hcb5b)
      h_diff hs0sel hs1sel hs2sel hs3sel hssum hb0dec hb1dec hb2dec hb3dec hlr0 hlr1 hlr2 hlr3
      hll0 hhl0 hll1 hhl1 hll2 hhl2 hll3 hhl3
      hp00 hp01 hp02 hp03 hp10 hp11 hp12 hp13 hp20 hp21 hp22 hp23 hp30 hp31 hp32 hp33
  · exact ⟨Or.inr ⟨bool_of_mul_pred _hE2, bool_of_mul_pred _hE2, h_clk⟩,
      Or.inr ⟨bool_of_mul_pred _hE2, a_isU64, h_clk.at_four⟩,
      (bool_of_mul_pred _hE2)⟩

end SP1Clean.ShiftLeftChip.SoundSll
