import SP1Clean.Machine.Grounding.Contracts
import SP1Clean.Alignment.Chips.LoadX0Chip.Contracts

/-! # LoadX0 instruction grounding -/

open LeanRV64D

namespace SP1Clean.Soundness

open Sail LeanRV64D LeanRV64D.Functions
open Air.Flat Circuit
open SP1Clean.Soundness.Target
open SP1Clean.Soundness.TimedGrounding
open SP1Clean.Semantics
open SP1Clean.Channels (StateMsg MemoryMsg memoryChannel byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

section

variable [Fact (2 ^ 25 < p)]

/-- The LoadX0 descriptor in the supported Core registry. -/
def loadX0ChipDescriptor : SupportedChip p :=
  ⟨.loadX0, LoadX0Chip.kind, LoadX0Chip.circuit, LoadX0Chip.generation, rfl⟩

omit [Fact (2 ^ 25 < p)] in
theorem loadX0ChipDescriptor_table :
    (loadX0ChipDescriptor (p := p)).table =
      ({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } : Component (ZMod p)) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadX0ChipDescriptor_rdGuard :
    (loadX0ChipDescriptor (p := p)).rdGuard = .onlyX0 := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadX0ChipDescriptor_view (input : LoadX0Chip.Inputs (ZMod p))
    (output : LoadX0Chip.Columns (ZMod p)) :
    (loadX0ChipDescriptor (p := p)).kind.view input output =
      LoadX0Chip.rowView input output := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadX0ChipDescriptor_ramAccess (input : LoadX0Chip.Inputs (ZMod p))
    (output : LoadX0Chip.Columns (ZMod p)) :
    (loadX0ChipDescriptor (p := p)).kind.ramAccess input output =
      some (LoadX0Chip.ramAccessView input output) := rfl

omit [Fact (2 ^ 25 < p)] in
theorem loadX0ChipDescriptor_assumptions_iff
    (env : Environment (ZMod p)) :
    (loadX0ChipDescriptor (p := p)).table.CircuitAssumptions env ↔
      LoadX0Chip.Assumptions
        (circuitRowInputOf LoadX0Chip.circuit LoadX0Chip.generation env) env.data := by
  chipAssumptionsIff loadX0

omit [Fact (2 ^ 25 < p)] in
/-- Assemble LoadX0's assumptions from the grounded base, immediate, and prior RAM word. -/
theorem loadX0Assumptions_env
    (env : Environment (ZMod p)) (data : ProverData (ZMod p))
    (base : Word.isU64
      ((circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView env).adapter.op_b_memory.prev_value))
    (immediate : Word.isU64
      (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView env).adapter.op_c)
    (ram : Word.isU64
      (circuitRamAccessOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.ramAccessView env).priorValue) :
    LoadX0Chip.Assumptions
      (circuitRowInputOf LoadX0Chip.circuit LoadX0Chip.generation env) data := by
  chipLoadAssumptionsEnv loadX0

/-- Specialize the folded semantic-row transport to LoadX0. -/
theorem loadX0Spec_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (h : ((loadX0ChipDescriptor (p := p)).decodeRow data physical).chipSpec data) :
    LoadX0Chip.Spec
      (circuitRowInputOf LoadX0Chip.circuit LoadX0Chip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadX0Chip.circuit LoadX0Chip.generation
        (Environment.fromArray physical data))
      data := by
  unfold loadX0ChipDescriptor at h
  exact chipSpec_of_literalDescriptor LoadX0Chip.kind LoadX0Chip.circuit LoadX0Chip.generation
    rfl .loadX0 data physical h

/-- Specialize the folded readiness transport to LoadX0. -/
theorem loadX0AdvanceReady_of_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (program : GuestProgram) (state : SailState)
    (h : LoadX0Chip.advanceReady
      (circuitRowInputOf LoadX0Chip.circuit LoadX0Chip.generation
        (Environment.fromArray physical data))
      (circuitRowOutputOf LoadX0Chip.circuit LoadX0Chip.generation
        (Environment.fromArray physical data))
      program state) :
    ((loadX0ChipDescriptor (p := p)).decodeRow data physical).kind.advanceReady
      ((loadX0ChipDescriptor (p := p)).decodeRow data physical).inputs
      ((loadX0ChipDescriptor (p := p)).decodeRow data physical).cols
      program state := by
  unfold loadX0ChipDescriptor
  apply advanceReady_of_literalDescriptor LoadX0Chip.kind LoadX0Chip.circuit LoadX0Chip.generation
    rfl .loadX0
    data physical program state
  exact h

omit [Fact (2 ^ 25 < p)] in
/-- LoadX0's folded view exposes its physical `x0` route flag without evaluating the output. -/
theorem loadX0View_opA0 (env : Environment (ZMod p)) :
    (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView env).adapter.op_a_0 =
      Expression.eval env
        (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).adapter.op_a_0 := by
  rw [circuitRowViewOf_eq_typed]
  simp only [LoadX0Chip.rowView]
  rw [circuitRowInputOf_eq_eval]
  change (Eval.eval env (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0)).adapter.op_a_0 = _
  rw [ProvableStruct.eval_var_eq_eval]
  exact Readers.ITypeReader.eval_opA0 env _

omit [Fact (2 ^ 25 < p)] in
/-- LoadX0's folded view exposes the seven-selector activity sum. -/
theorem loadX0View_isReal (env : Environment (ZMod p)) :
    (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView env).is_real =
      Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_lb +
        Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_lbu +
        Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_lh +
        Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_lhu +
        Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_lw +
        Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_lwu +
        Expression.eval env
          (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0).is_ld := by
  rw [circuitRowViewOf_eq_typed]
  simp only [LoadX0Chip.rowView, LoadX0Chip.isReal]
  rw [circuitRowInputOf_eq_eval]
  change LoadX0Chip.isReal (Eval.eval env (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0)) = _
  rw [LoadX0Chip.isReal, ProvableStruct.eval_var_eq_eval]
  simp only [circuit_norm]

omit [Fact (2 ^ 25 < p)] in
private theorem loadX0Val_of_binary {b : ZMod p} (h : b = 0 ∨ b = 1) :
    b.val = 0 ∨ b.val = 1 := by
  have : Fact (1 < p) := ⟨by
    have := Fact.out (p := 2 ^ 17 < p)
    omega⟩
  rcases h with h | h <;> rw [h] <;> simp [ZMod.val_one]

omit [Fact (2 ^ 25 < p)] in
private theorem loadX0OneHot7_atMost {b0 b1 b2 b3 b4 b5 b6 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1)
    (h2 : b2 = 0 ∨ b2 = 1) (h3 : b3 = 0 ∨ b3 = 1)
    (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (h6 : b6 = 0 ∨ b6 = 1)
    (hsum : (b0 + b1 + b2 + b3 + b4 + b5 + b6) *
      (b0 + b1 + b2 + b3 + b4 + b5 + b6 - 1) = 0) :
    b0.val + b1.val + b2.val + b3.val + b4.val + b5.val + b6.val ≤ 1 := by
  have : Fact (1 < p) := ⟨by
    have := Fact.out (p := 2 ^ 17 < p)
    omega⟩
  have hp : 8 < p := by
    have := Fact.out (p := 2 ^ 17 < p)
    omega
  set total := b0 + b1 + b2 + b3 + b4 + b5 + b6 with totalEq
  have hvals :
      (b0.val = 0 ∨ b0.val = 1) ∧ (b1.val = 0 ∨ b1.val = 1) ∧
      (b2.val = 0 ∨ b2.val = 1) ∧ (b3.val = 0 ∨ b3.val = 1) ∧
      (b4.val = 0 ∨ b4.val = 1) ∧ (b5.val = 0 ∨ b5.val = 1) ∧
      (b6.val = 0 ∨ b6.val = 1) :=
    ⟨loadX0Val_of_binary h0, loadX0Val_of_binary h1, loadX0Val_of_binary h2,
      loadX0Val_of_binary h3, loadX0Val_of_binary h4, loadX0Val_of_binary h5,
      loadX0Val_of_binary h6⟩
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := hvals
  have totalCast :
      total = ((b0.val + b1.val + b2.val + b3.val + b4.val + b5.val + b6.val : ℕ) : ZMod p) := by
    rw [totalEq]
    push_cast [ZMod.natCast_zmod_val]
    ring
  have totalVal :
      total.val = b0.val + b1.val + b2.val + b3.val + b4.val + b5.val + b6.val := by
    rw [totalCast]
    exact ZMod.val_natCast_of_lt (by omega)
  have totalBinary : total.val = 0 ∨ total.val = 1 := by
    rcases bool_of_mul_pred hsum with h | h
    · left
      rw [h, ZMod.val_zero]
    · right
      rw [h, ZMod.val_one]
  omega

omit [Fact (2 ^ 25 < p)] in
private theorem loadX0OneHot7 {b0 b1 b2 b3 b4 b5 b6 : ZMod p}
    (h0 : b0 = 0 ∨ b0 = 1) (h1 : b1 = 0 ∨ b1 = 1)
    (h2 : b2 = 0 ∨ b2 = 1) (h3 : b3 = 0 ∨ b3 = 1)
    (h4 : b4 = 0 ∨ b4 = 1) (h5 : b5 = 0 ∨ b5 = 1)
    (h6 : b6 = 0 ∨ b6 = 1)
    (hsum : b0 + b1 + b2 + b3 + b4 + b5 + b6 = 1) :
    (b0 = 1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0) ∨
      (b1 = 1 ∧ b0 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0) ∨
      (b2 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0) ∨
      (b3 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0) ∨
      (b4 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b5 = 0 ∧ b6 = 0) ∨
      (b5 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b6 = 0) ∨
      (b6 = 1 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0) := by
  have atMost := loadX0OneHot7_atMost h0 h1 h2 h3 h4 h5 h6 (by
    rw [hsum]
    simp)
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;>
    rcases h6 with rfl | rfl
  all_goals
    simp only [ZMod.val_zero, ZMod.val_one] at atMost
    first | omega | simp at hsum ⊢

omit [Fact (2 ^ 25 < p)] in
/-- An active LoadX0 row selects exactly one of its seven upstream load opcodes. -/
theorem loadX0_oneHot
    (input : LoadX0Chip.Inputs (ZMod p))
    (cols : LoadX0Chip.Columns (ZMod p))
    (data : ProverData (ZMod p))
    (spec : LoadX0Chip.Spec input cols data)
    (real : LoadX0Chip.isReal input = 1) :
    (input.is_lb = 1 ∧ input.is_lbu = 0 ∧ input.is_lh = 0 ∧ input.is_lhu = 0 ∧
      input.is_lw = 0 ∧ input.is_lwu = 0 ∧ input.is_ld = 0) ∨
    (input.is_lbu = 1 ∧ input.is_lb = 0 ∧ input.is_lh = 0 ∧ input.is_lhu = 0 ∧
      input.is_lw = 0 ∧ input.is_lwu = 0 ∧ input.is_ld = 0) ∨
    (input.is_lh = 1 ∧ input.is_lb = 0 ∧ input.is_lbu = 0 ∧ input.is_lhu = 0 ∧
      input.is_lw = 0 ∧ input.is_lwu = 0 ∧ input.is_ld = 0) ∨
    (input.is_lhu = 1 ∧ input.is_lb = 0 ∧ input.is_lbu = 0 ∧ input.is_lh = 0 ∧
      input.is_lw = 0 ∧ input.is_lwu = 0 ∧ input.is_ld = 0) ∨
    (input.is_lw = 1 ∧ input.is_lb = 0 ∧ input.is_lbu = 0 ∧ input.is_lh = 0 ∧
      input.is_lhu = 0 ∧ input.is_lwu = 0 ∧ input.is_ld = 0) ∨
    (input.is_lwu = 1 ∧ input.is_lb = 0 ∧ input.is_lbu = 0 ∧ input.is_lh = 0 ∧
      input.is_lhu = 0 ∧ input.is_lw = 0 ∧ input.is_ld = 0) ∨
    (input.is_ld = 1 ∧ input.is_lb = 0 ∧ input.is_lbu = 0 ∧ input.is_lh = 0 ∧
      input.is_lhu = 0 ∧ input.is_lw = 0 ∧ input.is_lwu = 0) := by
  obtain ⟨_, _, _, lb, lbu, lh, lhu, lw, lwu, ld, _⟩ := spec
  exact loadX0OneHot7 lb lbu lh lhu lw lwu ld (by
    simpa only [LoadX0Chip.isReal] using real)

omit [Fact (2 ^ 25 < p)] in
/-- The `AddressOperation` input physically composed by LoadX0. -/
def loadX0AddressInput (input : LoadX0Chip.Inputs (ZMod p)) :
    AddressOperation.Inputs (ZMod p) :=
  ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0],
    input.offset_bit[1], input.offset_bit[2], LoadX0Chip.isReal input⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem loadX0ByteEvidence
    (input : LoadX0Chip.Inputs (ZMod p)) (state : SailState) (opcode : ZMod p)
    (opcodeEq : LoadX0Chip.opcodeVal input = opcode)
    (rawLt :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat < 2 ^ 48)
    (low : 2 ^ 16 ≤
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat)
    (offsetEq :
      addressOffset (loadX0AddressInput input) =
        (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8)
    (memoryAt : ∀ k, addressOffset (loadX0AddressInput input) + k < 8 →
      ∃ byte : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + k]? =
            some byte) :
    LoadX0Chip.opcodeVal input = opcode ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 1 ≤ 2 ^ 48 ∧
      2 ^ 16 ≤ (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat ∧
      ∃ byte : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat]? = some byte := by
  have offsetLt : addressOffset (loadX0AddressInput input) < 8 := by
    rw [offsetEq]
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨byte, memory⟩ := memoryAt 0 (by simpa only [Nat.add_zero] using offsetLt)
  rw [Nat.add_zero] at memory
  exact ⟨opcodeEq, Nat.add_one_le_iff.mpr rawLt, low, byte, memory⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem loadX0HalfEvidence
    (input : LoadX0Chip.Inputs (ZMod p)) (state : SailState) (opcode : ZMod p)
    (opcodeEq : LoadX0Chip.opcodeVal input = opcode)
    (bit₀ : input.offset_bit[0] = 0)
    (rawLt :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat < 2 ^ 48)
    (low : 2 ^ 16 ≤
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat)
    (offsetEq :
      addressOffset (loadX0AddressInput input) =
        (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8)
    (memoryAt : ∀ k, addressOffset (loadX0AddressInput input) + k < 8 →
      ∃ byte : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + k]? =
            some byte) :
    LoadX0Chip.opcodeVal input = opcode ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 2 = 0 ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 2 ≤ 2 ^ 48 ∧
      2 ^ 16 ≤ (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat ∧
      ∃ byte₀ byte₁ : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat]? =
            some byte₀ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 1]? =
            some byte₁ := by
  have alignment :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
    rw [← offsetEq]
    simp only [addressOffset, loadX0AddressInput, bit₀, ZMod.val_zero]
    omega
  have offsetAlignment : addressOffset (loadX0AddressInput input) % 2 = 0 := by
    rw [offsetEq, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 8)]
    exact alignment
  have offsetLt : addressOffset (loadX0AddressInput input) < 8 := by
    rw [offsetEq]
    exact Nat.mod_lt _ (by norm_num)
  have high :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 2 ≤ 2 ^ 48 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero alignment
    omega
  obtain ⟨byte₀, memory₀⟩ := memoryAt 0 (by omega)
  obtain ⟨byte₁, memory₁⟩ := memoryAt 1 (by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero offsetAlignment
    omega)
  rw [Nat.add_zero] at memory₀
  exact ⟨opcodeEq, alignment, high, low, byte₀, byte₁, memory₀, memory₁⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem loadX0WordEvidence
    (input : LoadX0Chip.Inputs (ZMod p)) (state : SailState) (opcode : ZMod p)
    (opcodeEq : LoadX0Chip.opcodeVal input = opcode)
    (bit₀ : input.offset_bit[0] = 0) (bit₁ : input.offset_bit[1] = 0)
    (rawLt :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat < 2 ^ 48)
    (low : 2 ^ 16 ≤
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat)
    (offsetEq :
      addressOffset (loadX0AddressInput input) =
        (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8)
    (memoryAt : ∀ k, addressOffset (loadX0AddressInput input) + k < 8 →
      ∃ byte : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + k]? =
            some byte) :
    LoadX0Chip.opcodeVal input = opcode ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 4 = 0 ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 4 ≤ 2 ^ 48 ∧
      2 ^ 16 ≤ (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat ∧
      ∃ byte₀ byte₁ byte₂ byte₃ : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat]? =
            some byte₀ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 1]? =
            some byte₁ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 2]? =
            some byte₂ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 3]? =
            some byte₃ := by
  have alignment :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 8)]
    rw [← offsetEq]
    simp only [addressOffset, loadX0AddressInput, bit₀, bit₁, ZMod.val_zero]
    omega
  have offsetAlignment : addressOffset (loadX0AddressInput input) % 4 = 0 := by
    rw [offsetEq, Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 8)]
    exact alignment
  have high :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 4 ≤ 2 ^ 48 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero alignment
    omega
  obtain ⟨byte₀, memory₀⟩ := memoryAt 0 (by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero offsetAlignment
    omega)
  obtain ⟨byte₁, memory₁⟩ := memoryAt 1 (by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero offsetAlignment
    omega)
  obtain ⟨byte₂, memory₂⟩ := memoryAt 2 (by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero offsetAlignment
    omega)
  obtain ⟨byte₃, memory₃⟩ := memoryAt 3 (by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero offsetAlignment
    omega)
  rw [Nat.add_zero] at memory₀
  exact ⟨opcodeEq, alignment, high, low, byte₀, byte₁, byte₂, byte₃,
    memory₀, memory₁, memory₂, memory₃⟩

omit [Fact (2 ^ 17 < p)] [Fact (2 ^ 25 < p)] in
private theorem loadX0DoubleEvidence
    (input : LoadX0Chip.Inputs (ZMod p)) (state : SailState) (opcode : ZMod p)
    (opcodeEq : LoadX0Chip.opcodeVal input = opcode)
    (bit₀ : input.offset_bit[0] = 0) (bit₁ : input.offset_bit[1] = 0)
    (bit₂ : input.offset_bit[2] = 0)
    (rawLt :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat < 2 ^ 48)
    (low : 2 ^ 16 ≤
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat)
    (offsetEq :
      addressOffset (loadX0AddressInput input) =
        (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8)
    (memoryAt : ∀ k, addressOffset (loadX0AddressInput input) + k < 8 →
      ∃ byte : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + k]? =
            some byte) :
    LoadX0Chip.opcodeVal input = opcode ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8 = 0 ∧
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 8 ≤ 2 ^ 48 ∧
      2 ^ 16 ≤ (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat ∧
      ∃ byte₀ byte₁ byte₂ byte₃ byte₄ byte₅ byte₆ byte₇ : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat]? =
            some byte₀ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 1]? =
            some byte₁ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 2]? =
            some byte₂ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 3]? =
            some byte₃ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 4]? =
            some byte₄ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 5]? =
            some byte₅ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 6]? =
            some byte₆ ∧
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 7]? =
            some byte₇ := by
  have alignment :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8 = 0 := by
    rw [← offsetEq]
    simp [addressOffset, loadX0AddressInput, bit₀, bit₁, bit₂]
  have high :
      (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + 8 ≤ 2 ^ 48 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero alignment
    omega
  have offsetZero : addressOffset (loadX0AddressInput input) = 0 := by
    simp [addressOffset, loadX0AddressInput, bit₀, bit₁, bit₂]
  obtain ⟨byte₀, memory₀⟩ := memoryAt 0 (by omega)
  obtain ⟨byte₁, memory₁⟩ := memoryAt 1 (by omega)
  obtain ⟨byte₂, memory₂⟩ := memoryAt 2 (by omega)
  obtain ⟨byte₃, memory₃⟩ := memoryAt 3 (by omega)
  obtain ⟨byte₄, memory₄⟩ := memoryAt 4 (by omega)
  obtain ⟨byte₅, memory₅⟩ := memoryAt 5 (by omega)
  obtain ⟨byte₆, memory₆⟩ := memoryAt 6 (by omega)
  obtain ⟨byte₇, memory₇⟩ := memoryAt 7 (by omega)
  rw [Nat.add_zero] at memory₀
  exact ⟨opcodeEq, alignment, high, low, byte₀, byte₁, byte₂, byte₃,
    byte₄, byte₅, byte₆, byte₇, memory₀, memory₁, memory₂, memory₃,
    memory₄, memory₅, memory₆, memory₇⟩

omit [Fact (2 ^ 25 < p)] in
/-- Turn LoadX0's semantic chip contract and an authenticated aligned RAM cell into the exact
seven-opcode readiness disjunction consumed by its Sail bridge. The width-specific helpers above
keep the large disjunction out of the dependent whole-chip grounding proof. -/
theorem loadX0AdvanceReady_of_semanticFacts
    (input : LoadX0Chip.Inputs (ZMod p))
    (cols : LoadX0Chip.Columns (ZMod p))
    (data : ProverData (ZMod p)) (program : GuestProgram) (state : SailState)
    (spec : LoadX0Chip.Spec input cols data)
    (real : LoadX0Chip.isReal input = 1)
    (guard : input.adapter.op_a = 0)
    (pcBound : input.state.pc[0].val < 2 ^ 16)
    (baseBound : Word.isU64 input.op_b_val)
    (immediateBound : Word.isU64 input.op_c_imm)
    (memoryAt : ∀ k, addressOffset (loadX0AddressInput input) + k < 8 →
      ∃ byte : BitVec 8,
        state.mem[
          (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat + k]? =
            some byte) :
    LoadX0Chip.advanceReady input cols program state := by
  have oneHot := loadX0_oneHot input cols data spec real
  have addressFacts := AddressOperation.effectiveAddress_facts
    baseBound immediateBound (AddressOperation.validAddress_of_spec (spec.1.2.2.2 real))
  have offsetEq :
      addressOffset (loadX0AddressInput input) =
        (AddressOperation.effectiveAddress (loadX0AddressInput input)).toNat % 8 := by
    simpa only [addressOffset, loadX0AddressInput] using addressFacts.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ldGate, wordGate, halfGate, _, _⟩ := spec
  unfold LoadX0Chip.advanceReady
  refine ⟨guard, pcBound, ?_⟩
  rcases oneHot with lb | lbu | lh | lhu | lw | lwu | ld
  · apply Or.inl
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0ByteEvidence input state ((loadOpcode 1 false).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, lb.1, lb.2.1,
          lb.2.2.1, lb.2.2.2.1, lb.2.2.2.2.1, lb.2.2.2.2.2.1,
          lb.2.2.2.2.2.2]) addressFacts.1 addressFacts.2.1 offsetEq memoryAt
  · apply Or.inr
    apply Or.inl
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0ByteEvidence input state ((loadOpcode 1 true).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, lbu.1, lbu.2.1,
          lbu.2.2.1, lbu.2.2.2.1, lbu.2.2.2.2.1, lbu.2.2.2.2.2.1,
          lbu.2.2.2.2.2.2]) addressFacts.1 addressFacts.2.1 offsetEq memoryAt
  · apply Or.inr
    apply Or.inr
    apply Or.inl
    have bit₀ : input.offset_bit[0] = 0 := by
      simpa [lh.1, lh.2.1, lh.2.2.1, lh.2.2.2.1, lh.2.2.2.2.1,
        lh.2.2.2.2.2.1, lh.2.2.2.2.2.2] using halfGate
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0HalfEvidence input state ((loadOpcode 2 false).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, lh.1, lh.2.1,
          lh.2.2.1, lh.2.2.2.1, lh.2.2.2.2.1, lh.2.2.2.2.2.1,
          lh.2.2.2.2.2.2]) bit₀ addressFacts.1 addressFacts.2.1 offsetEq memoryAt
  · apply Or.inr
    iterate 2 apply Or.inr
    apply Or.inl
    have bit₀ : input.offset_bit[0] = 0 := by
      simpa [lhu.1, lhu.2.1, lhu.2.2.1, lhu.2.2.2.1, lhu.2.2.2.2.1,
        lhu.2.2.2.2.2.1, lhu.2.2.2.2.2.2] using halfGate
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0HalfEvidence input state ((loadOpcode 2 true).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, lhu.1, lhu.2.1,
          lhu.2.2.1, lhu.2.2.2.1, lhu.2.2.2.2.1, lhu.2.2.2.2.2.1,
          lhu.2.2.2.2.2.2]) bit₀ addressFacts.1 addressFacts.2.1 offsetEq memoryAt
  · apply Or.inr
    iterate 3 apply Or.inr
    apply Or.inl
    have bit₀ : input.offset_bit[0] = 0 := by
      simpa [lw.1, lw.2.1, lw.2.2.1, lw.2.2.2.1, lw.2.2.2.2.1,
        lw.2.2.2.2.2.1, lw.2.2.2.2.2.2] using halfGate
    have bit₁ : input.offset_bit[1] = 0 := by
      simpa [lw.1, lw.2.1, lw.2.2.1, lw.2.2.2.1, lw.2.2.2.2.1,
        lw.2.2.2.2.2.1, lw.2.2.2.2.2.2] using wordGate
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0WordEvidence input state ((loadOpcode 4 false).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, lw.1, lw.2.1,
          lw.2.2.1, lw.2.2.2.1, lw.2.2.2.2.1, lw.2.2.2.2.2.1,
          lw.2.2.2.2.2.2]) bit₀ bit₁ addressFacts.1 addressFacts.2.1 offsetEq memoryAt
  · apply Or.inr
    iterate 4 apply Or.inr
    apply Or.inl
    have bit₀ : input.offset_bit[0] = 0 := by
      simpa [lwu.1, lwu.2.1, lwu.2.2.1, lwu.2.2.2.1, lwu.2.2.2.2.1,
        lwu.2.2.2.2.2.1, lwu.2.2.2.2.2.2] using halfGate
    have bit₁ : input.offset_bit[1] = 0 := by
      simpa [lwu.1, lwu.2.1, lwu.2.2.1, lwu.2.2.2.1, lwu.2.2.2.2.1,
        lwu.2.2.2.2.2.1, lwu.2.2.2.2.2.2] using wordGate
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0WordEvidence input state ((loadOpcode 4 true).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, lwu.1, lwu.2.1,
          lwu.2.2.1, lwu.2.2.2.1, lwu.2.2.2.2.1, lwu.2.2.2.2.2.1,
          lwu.2.2.2.2.2.2]) bit₀ bit₁ addressFacts.1 addressFacts.2.1 offsetEq memoryAt
  · apply Or.inr
    iterate 5 apply Or.inr
    have bit₀ : input.offset_bit[0] = 0 := by
      simpa [ld.1, ld.2.1, ld.2.2.1, ld.2.2.2.1, ld.2.2.2.2.1,
        ld.2.2.2.2.2.1, ld.2.2.2.2.2.2] using halfGate
    have bit₁ : input.offset_bit[1] = 0 := by
      simpa [ld.1, ld.2.1, ld.2.2.1, ld.2.2.2.1, ld.2.2.2.2.1,
        ld.2.2.2.2.2.1, ld.2.2.2.2.2.2] using wordGate
    have bit₂ : input.offset_bit[2] = 0 := by
      simpa [ld.1] using ldGate
    simpa only [loadX0AddressInput, AddressOperation.effectiveAddress,
      LoadX0Chip.Inputs.op_b_val, LoadX0Chip.Inputs.op_c_imm] using
      loadX0DoubleEvidence input state ((loadOpcode 8 false).toNat : ZMod p) (by
        simp [LoadX0Chip.opcodeVal, loadOpcode, Opcode.toNat, ld.1, ld.2.1,
          ld.2.2.1, ld.2.2.2.1, ld.2.2.2.2.1, ld.2.2.2.2.2.1,
          ld.2.2.2.2.2.2]) bit₀ bit₁ bit₂ addressFacts.1 addressFacts.2.1 offsetEq memoryAt

omit [Fact (2 ^ 25 < p)] in
theorem LoadX0Chip.ramTimestampContract :
    CircuitRamAccessTimestampContract (p := p) (LoadX0Chip.circuit (p := p))
      LoadX0Chip.rowView
      (fun input cols => some (LoadX0Chip.ramAccessView input cols)) := by
  let input : Var LoadX0Chip.Inputs (ZMod p) := varFromOffset LoadX0Chip.Inputs 0
  let offset := size LoadX0Chip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], input.is_lb + input.is_lbu + input.is_lh + input.is_lhu +
        input.is_lw + input.is_lwu + input.is_ld⟩
  let isReal := input.is_lb + input.is_lbu + input.is_lh + input.is_lhu +
    input.is_lw + input.is_lwu + input.is_ld
  let readerInput : Var Readers.MemoryAccess.Inputs (ZMod p) :=
    ⟨input.memory_access, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536,
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[0],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[1],
      (AddressOperation.alignedValue addressInput
        ((AddressOperation.circuit (p := p)).output addressInput offset))[2],
      input.memory_access.prev_value, isReal⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, addressInput, isReal, readerInput, LoadX0Chip.circuit,
      LoadX0Chip.main, Readers.MemoryAccess.circuit, AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    constructor <;>
      simp only [input, isReal, readerInput, LoadX0Chip.circuit, LoadX0Chip.rowView,
        LoadX0Chip.ramAccessView, LoadX0Chip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem LoadX0Chip.ramAddressContract :
    CircuitRamAddressContract (p := p) (LoadX0Chip.circuit (p := p))
      (fun input cols => some (LoadX0Chip.ramAccessView input cols))
      LoadX0Chip.isReal := by
  let input : Var LoadX0Chip.Inputs (ZMod p) := varFromOffset LoadX0Chip.Inputs 0
  let offset := size LoadX0Chip.Inputs
  let addressInput : Var AddressOperation.Inputs (ZMod p) :=
    ⟨input.op_b_val, input.op_c_imm, input.offset_bit[0], input.offset_bit[1],
      input.offset_bit[2], input.is_lb + input.is_lbu + input.is_lh + input.is_lhu +
        input.is_lw + input.is_lwu + input.is_ld⟩
  refine .intro offset addressInput ?_ ?_ ?_
  · simp only [input, offset, addressInput, LoadX0Chip.circuit, LoadX0Chip.main,
      AddressOperation.circuit, circuit_norm]
  · intro env access haccess
    obtain rfl := Option.some.inj haccess
    simp only [input, offset, addressInput, LoadX0Chip.circuit,
      LoadX0Chip.ramAccessView, AddressOperation.alignedValue,
      AddressOperation.circuit, circuit_norm]
    simp only [FormalCircuitBase.output, circuit_norm]
  · intro env
    simp only [input, addressInput, LoadX0Chip.isReal, circuit_norm]

omit [Fact (2 ^ 25 < p)] in
theorem LoadX0Chip.immutableItypeTimestampContract :
    CircuitImmutableITypeTimestampContract (p := p) (LoadX0Chip.circuit (p := p))
      LoadX0Chip.rowView := by
  let input : Var LoadX0Chip.Inputs (ZMod p) := varFromOffset LoadX0Chip.Inputs 0
  let offset := size LoadX0Chip.Inputs
  let isReal := input.is_lb + input.is_lbu + input.is_lh + input.is_lhu +
    input.is_lw + input.is_lwu + input.is_ld
  let opcode := 29 * input.is_lb + 32 * input.is_lbu + 30 * input.is_lh +
    33 * input.is_lhu + 31 * input.is_lw + 34 * input.is_lwu + 35 * input.is_ld
  let readerInput : Var Readers.ITypeReaderImmutable.Inputs (ZMod p) :=
    ⟨input.adapter, isReal, isReal, input.state.clk_high,
      input.state.clk_0_16 + input.state.clk_16_24 * 65536, input.state.pc, opcode⟩
  refine .intro (offset + 4) readerInput ?_ ?_
  · simp only [input, offset, isReal, opcode, readerInput, LoadX0Chip.circuit,
      LoadX0Chip.main, Readers.ITypeReaderImmutable.circuit, circuit_norm]
  · intro env
    constructor <;>
      simp only [input, isReal, readerInput, LoadX0Chip.rowView,
        LoadX0Chip.isReal, LoadX0Chip.opcodeVal, Circuits.Types.ITypeReader.toAdapterView,
        circuit_norm]

theorem loadX0Chip_viewOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    (DecodedInstructionRow.toChipRow
      ⟨loadX0ChipDescriptor (p := p), physical⟩ data).view =
      circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView
        (Environment.fromArray physical data) := by
  chipViewOfDecoded loadX0

theorem loadX0Chip_ramAccessOf_decoded
    (data : ProverData (ZMod p)) (physical : Array (ZMod p)) :
    decodedRamAccess ⟨loadX0ChipDescriptor (p := p), physical⟩ data =
      circuitRamAccessOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.ramAccessView
        (Environment.fromArray physical data) := by
  chipRamAccessOfDecoded loadX0

theorem loadX0Chip_viewClockBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (guarantees : ({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ViewClockBounds (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView
      (Environment.fromArray physical data)) := by
  chipViewClockBoundsEnv loadX0

theorem loadX0Chip_timestampBounds_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (guarantees : ({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } :
      Component (ZMod p)).operations.ChannelGuarantees byteChannel.toRaw
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    ImmutableRamTimestampBounds
      (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView
        (Environment.fromArray physical data))
      (circuitRamAccessOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.ramAccessView
        (Environment.fromArray physical data)) := by
  rw [circuitRowViewOf_eq] at real ⊢
  rw [circuitRamAccessOf_eq]
  exact immutableRamTimestampBounds_of_contracts LoadX0Chip.circuit LoadX0Chip.generation
    LoadX0Chip.rowView LoadX0Chip.ramAccessView LoadX0Chip.ramTimestampContract
    LoadX0Chip.immutableItypeTimestampContract data physical constraints guarantees real

omit [Fact (2 ^ 25 < p)] in
theorem loadX0Chip_isRam_env
    (data : ProverData (ZMod p)) (physical : Array (ZMod p))
    (constraints : ({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } :
      Component (ZMod p)).operations.ConstraintsHold
        (Environment.fromArray physical data))
    (real : (circuitRowViewOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.rowView
      (Environment.fromArray physical data)).is_real = 1) :
    RamAccessIsRam
      (circuitRamAccessOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.ramAccessView
        (Environment.fromArray physical data)) := by
  chipIsRamEnv loadX0 LoadX0Chip.isReal

theorem loadX0Chip_viewClockBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadX0ChipDescriptor (p := p))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ViewClockBounds (decoded.toChipRow data).view := by
  chipViewClockBounds loadX0

theorem loadX0Chip_timestampBounds
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadX0ChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (guarantees : decoded.chip.table.operations.ChannelGuarantees byteChannel.toRaw
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    ImmutableRamTimestampBounds (decoded.toChipRow data).view
      (decodedRamAccess decoded data) := by
  chipTimestampBounds loadX0

theorem loadX0Chip_isRam
    (decoded : DecodedInstructionRow p) (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadX0ChipDescriptor (p := p))
    (constraints : decoded.chip.table.operations.ConstraintsHold
      (decoded.environment data))
    (real : (decoded.toChipRow data).view.is_real = 1) :
    RamAccessIsRam (decodedRamAccess decoded data) := by
  chipIsRam loadX0

omit [Fact (2 ^ 25 < p)] in
/-- LoadX0's public exposed Memory list evaluates to the immutable RAM/I-type six-message layout. -/
theorem loadX0Chip_memoryInteractionValues_eq (env : Environment (ZMod p)) :
    ({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } : Component (ZMod p)).operations.interactionValuesWith
        (memoryChannel (p := p)).toRaw env =
      (immutableRamMemoryInteractions
        (LoadX0Chip.rowView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0))
          (Eval.eval env ((LoadX0Chip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0) (size LoadX0Chip.Inputs))))
        (LoadX0Chip.ramAccessView
          (Eval.eval env (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0))
          (Eval.eval env ((LoadX0Chip.circuit (p := p)).output
            (varFromOffset (F := ZMod p) LoadX0Chip.Inputs 0)
            (size LoadX0Chip.Inputs))))).map TypedInteraction.raw := by
  chipMemoryValues p loadX0 immutableRamMemoryInteractions
  simp only [ramPriorMessage, ramPushMessage, rtypePriorMessage, rtypeReadBackMessage,
    LoadX0Chip.rowView, LoadX0Chip.ramAccessView, LoadX0Chip.isReal,
    AddressOperation.alignedValue, Circuits.Types.ITypeReader.toAdapterView,
    LoadX0Chip.circuit, circuit_norm]
  simp only [FormalCircuitBase.output, circuit_norm]

/-- Lift LoadX0's evaluated six-message list to the folded decoded-row boundary. -/
theorem loadX0Chip_typedMemoryInteractions_eq (decoded : DecodedInstructionRow p)
    (data : ProverData (ZMod p))
    (hchip : decoded.chip = loadX0ChipDescriptor (p := p)) :
    decoded.interactionsWith data memoryChannel =
      immutableRamMemoryInteractions (decoded.toChipRow data).view
        (decodedRamAccess decoded data) := by
  chipTypedMemoryInteractions p loadX0 immutableRamMemoryInteractions

/-- LoadX0 instantiates the authenticated immutable RAM/I-type interaction shape. -/
noncomputable def loadX0Chip_immutableRamMemoryInteractionShape :
    ImmutableRamMemoryInteractionShape (loadX0ChipDescriptor (p := p)) where
  access := decodedRamAccess
  access_eq := by
    chipShapeAccessEq
  interactions := loadX0Chip_typedMemoryInteractions_eq


end

variable [Fact (2 ^ 25 < p)]

private theorem loadX0Chip_immutableLoadMemoryGroundingData_of_eq
    (chip : SupportedChip p) (shape : ImmutableRamMemoryInteractionShape chip)
    (chipEq : chip = loadX0ChipDescriptor (p := p))
    (shapeEq : HEq shape
      (loadX0Chip_immutableRamMemoryInteractionShape (p := p))) :
    ImmutableLoadMemoryChipGroundingData chip shape := by
  subst chip
  cases shapeEq
  constructor
  · exact rfl
  · exact loadX0Chip_viewClockBounds
  · exact loadX0Chip_timestampBounds
  · exact loadX0Chip_isRam
  · chip_field_rfl loadX0ChipDescriptor (p := p)
  · chip_field_rfl loadX0ChipDescriptor (p := p)
  · chip_field_rfl loadX0ChipDescriptor (p := p)
  · chip_field_rfl loadX0ChipDescriptor (p := p)
  · intro proverData decoded hchip staticInputs real program decode memory
    have pulled := immutableRamPulledWords_isU64_of_shape
      loadX0Chip_immutableRamMemoryInteractionShape decoded proverData hchip real memory
    chip_subst loadX0ChipDescriptor (p := p)
    chip_base_immediate loadX0Chip_viewOf_decoded, LoadX0Chip.circuit,
      LoadX0Chip.rowView
    have ram : Word.isU64
        (circuitRamAccessOf LoadX0Chip.circuit LoadX0Chip.generation
          LoadX0Chip.ramAccessView env).priorValue := by
      simpa only [loadX0Chip_immutableRamMemoryInteractionShape,
        loadX0Chip_ramAccessOf_decoded, env] using pulled.1
    have assumptions := loadX0Assumptions_env env proverData base immediate' ram
    change LoadX0Chip.Assumptions
      (({ circuit := LoadX0Chip.circuit (p := p), Assumptions := (LoadX0Chip.circuit (p := p)).Assumptions, generation := LoadX0Chip.generation } : Component (ZMod p)).rowInput env)
      proverData
    rw [← circuitRowInputOf_eq_component]
    exact assumptions
  · exact loadX0ChipDescriptor_rdGuard
  · intro proverData decoded hchip rowConstraints real
    chip_subst loadX0ChipDescriptor (p := p)
    rw [loadX0Chip_viewOf_decoded, loadX0View_opA0]
    let input : Var LoadX0Chip.Inputs (ZMod p) :=
      varFromOffset LoadX0Chip.Inputs 0
    let offset := size LoadX0Chip.Inputs
    have mainConstraints :
        Operations.ConstraintsHold (Environment.fromArray physical proverData)
          ((LoadX0Chip.main input).operations offset) :=
      (Component.constraintsHold_iff _).mp rowConstraints
    have realInput :
        Expression.eval (Environment.fromArray physical proverData) input.is_lb +
          Expression.eval (Environment.fromArray physical proverData) input.is_lbu +
          Expression.eval (Environment.fromArray physical proverData) input.is_lh +
          Expression.eval (Environment.fromArray physical proverData) input.is_lhu +
          Expression.eval (Environment.fromArray physical proverData) input.is_lw +
          Expression.eval (Environment.fromArray physical proverData) input.is_lwu +
          Expression.eval (Environment.fromArray physical proverData) input.is_ld = 1 := by
      unfold ChipRow.is_real at real
      rw [loadX0Chip_viewOf_decoded, loadX0View_isReal] at real
      exact real
    exact LoadX0Chip.eval_inputOpA0_eq_one_of_mainConstraints
      input offset (Environment.fromArray physical proverData) mainConstraints realInput
  · intro proverData decoded hchip staticInputs real guard program decode
      openInputs state operands sourceA pulls
    have rowConstraints := staticInputs.constraints
    have programSpec := staticInputs.programRowSpec real
    have chipSpec := staticInputs.chipSpec openInputs
    have isRam := loadX0Chip_isRam decoded proverData hchip rowConstraints real
    chip_subst loadX0ChipDescriptor (p := p)
    let env := Environment.fromArray physical proverData
    let input := circuitRowInputOf (p := p) LoadX0Chip.circuit LoadX0Chip.generation env
    let cols := circuitRowOutputOf (p := p) LoadX0Chip.circuit LoadX0Chip.generation env
    let access := circuitRamAccessOf LoadX0Chip.circuit LoadX0Chip.generation LoadX0Chip.ramAccessView env
    have decodedSpec :
        ((loadX0ChipDescriptor (p := p)).decodeRow proverData physical).chipSpec
          proverData := chipSpec
    have spec : LoadX0Chip.Spec input cols proverData := by
      simpa only [input, cols, env] using
        loadX0Spec_of_decoded proverData physical decodedSpec
    have realInput : LoadX0Chip.isReal input = 1 := by
      unfold ChipRow.is_real at real
      rw [loadX0Chip_viewOf_decoded, circuitRowViewOf_eq_typed] at real
      simpa only [input, cols, LoadX0Chip.rowView] using real
    have concreteAssumptions : LoadX0Chip.Assumptions input proverData :=
      (loadX0ChipDescriptor_assumptions_iff env).mp openInputs.assumptions
    obtain ⟨baseBound, immediateBound, priorBound⟩ := concreteAssumptions
    have guardInput : input.adapter.op_a = 0 := by
      unfold RdGuardFact at guard
      rw [loadX0ChipDescriptor_rdGuard] at guard
      change
        ((DecodedInstructionRow.mk loadX0ChipDescriptor physical).toChipRow
          proverData).view.adapter.op_a = 0 at guard
      rw [loadX0Chip_viewOf_decoded, circuitRowViewOf_eq_typed] at guard
      simpa only [input, cols, LoadX0Chip.rowView,
        Circuits.Types.ITypeReader.toAdapterView] using guard
    have pcBound : input.state.pc[0].val < 2 ^ 16 := by
      have bound := programSpec.2.1
      change
        ((DecodedInstructionRow.mk loadX0ChipDescriptor physical).toChipRow
          proverData).view.state.pc[0].val < 2 ^ 16 at bound
      rw [loadX0Chip_viewOf_decoded, circuitRowViewOf_eq_typed] at bound
      simpa only [input, cols, LoadX0Chip.rowView] using bound
    let addressInput : AddressOperation.Inputs (ZMod p) :=
      loadX0AddressInput input
    have accessAddress :
        access.address =
          AddressOperation.alignedValue addressInput cols.address_operation := by
      dsimp only [access]
      rw [circuitRamAccessOf_eq_typed]
      simp only [LoadX0Chip.ramAccessView, addressInput, loadX0AddressInput, input, cols]
    have effectiveAddress :=
      effectiveAddress_eq_ramCellBase_add_offset addressInput cols.address_operation
        access accessAddress (spec.1.2.2.2 realInput) baseBound immediateBound
    have stateBytes (i : Fin 8) :
        state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i.val) =
          some (wordBytes (Word.toBitVec64 access.priorValue))[i] := by
      have raw := ramPriorByte_of_immutableRamShape
        loadX0Chip_immutableRamMemoryInteractionShape
        (DecodedInstructionRow.mk loadX0ChipDescriptor physical) proverData
        rfl real isRam pulls i
      simpa only [loadX0Chip_immutableRamMemoryInteractionShape,
        loadX0Chip_ramAccessOf_decoded, access, env] using raw
    have memoryAt (k : ℕ) (bound : addressOffset addressInput + k < 8) :
        ∃ byte : BitVec 8,
          state.mem[(AddressOperation.effectiveAddress addressInput).toNat + k]? =
            some byte := by
      let i : Fin 8 := ⟨addressOffset addressInput + k, bound⟩
      refine ⟨(wordBytes (Word.toBitVec64 access.priorValue))[i], ?_⟩
      have get :
          state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + k) =
            some (wordBytes (Word.toBitVec64 access.priorValue))[i] := by
        calc
          state.mem.get? ((AddressOperation.effectiveAddress addressInput).toNat + k) =
              state.mem.get? ((ramCellOfAccess access).baseAddr.toNat + i.val) := by
                apply congrArg state.mem.get?
                rw [effectiveAddress]
                simp only [i]
                omega
          _ = some (wordBytes (Word.toBitVec64 access.priorValue))[i] := stateBytes i
      exact get
    refine loadX0AdvanceReady_of_decoded proverData physical program state ?_
    change LoadX0Chip.advanceReady input cols program state
    apply loadX0AdvanceReady_of_semanticFacts input cols proverData program state spec
      realInput guardInput pcBound baseBound immediateBound
    intro k bound
    change addressOffset addressInput + k < 8 at bound
    change ∃ byte : BitVec 8,
      state.mem[(AddressOperation.effectiveAddress addressInput).toNat + k]? =
        some byte
    exact memoryAt k bound

/-- LoadX0's residue for the shared immutable-load constructor. -/
theorem loadX0Chip_immutableLoadMemoryGroundingData :
    ImmutableLoadMemoryChipGroundingData
      (loadX0ChipDescriptor (p := p))
      loadX0Chip_immutableRamMemoryInteractionShape :=
  loadX0Chip_immutableLoadMemoryGroundingData_of_eq
    loadX0ChipDescriptor loadX0Chip_immutableRamMemoryInteractionShape rfl (HEq.rfl)

/-- **The LoadX0 bundle instance**, assembled by the shared immutable-load constructor. -/
theorem loadX0Chip_groundingContracts :
    ChipGroundingContracts (loadX0ChipDescriptor (p := p)) :=
  loadX0Chip_immutableLoadMemoryGroundingData.toContracts


end SP1Clean.Soundness
