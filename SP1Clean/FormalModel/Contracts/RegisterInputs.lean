module

public import SP1Clean.FormalModel.Contracts.Readers

/-! # Register inputs of sequential instructions

The active row supplies the destination and PC bounds received through the Program
channel and the low timestamps received through Memory. A disabled row retains
the routing requirements of its adapter. Operand ranges and opcode selection
remain in the individual chip contracts. The `circuit_norm` rules expose these conditions
once the proof has split an input into its individual columns.
-/

@[expose] public section

namespace SP1Clean.Readers

variable {p : ℕ} [Fact p.Prime]

/-- The destination, clock and address bounds needed to construct an R-type row. -/
@[circuit_norm] def RTypeReader.WitnessAccess (state : Circuits.Types.CPUState (ZMod p))
    (adapter : Circuits.Types.RTypeReader (ZMod p)) (active : ZMod p) : Prop :=
  adapter.op_a_0 = 0 ∧
  CPUState.Spec (CPUState.sequential state active) ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_a_memory, active, state.clkLow + 4⟩ ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_b_memory, active, state.clkLow + 3⟩ ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_c_memory, active, state.clkLow + 2⟩ ∧
  (active = 1 → adapter.op_a.val < 32 ∧
    state.pc[0].val < 2 ^ 16 ∧ state.pc[1].val < 2 ^ 16 ∧ state.pc[2].val < 2 ^ 16) ∧
  (active = 1 →
    adapter.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
    adapter.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
    adapter.op_c_memory.access_timestamp.prev_low.val < 2 ^ 24)

/-- Ordinary ALU rows additionally check the immediate copy. A real row supplies
all three prior timestamps even when it copies an immediate into operand C. -/
@[circuit_norm] def ALUTypeReader.WitnessAccess (state : Circuits.Types.CPUState (ZMod p))
    (adapter : Circuits.Types.ALUTypeReader (ZMod p)) (active : ZMod p) : Prop :=
  adapter.op_a_0 = 0 ∧
  (adapter.imm_c = 0 ∨ (active = 1 ∧ adapter.imm_c = 1)) ∧
  (adapter.imm_c *
      (adapter.op_c_memory.prev_value[0] - adapter.op_c[0]) = 0 ∧
    adapter.imm_c *
      (adapter.op_c_memory.prev_value[1] - adapter.op_c[1]) = 0 ∧
    adapter.imm_c *
      (adapter.op_c_memory.prev_value[2] - adapter.op_c[2]) = 0 ∧
    adapter.imm_c *
      (adapter.op_c_memory.prev_value[3] - adapter.op_c[3]) = 0) ∧
  CPUState.Spec (CPUState.sequential state active) ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_a_memory, active, state.clkLow + 4⟩ ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_b_memory, active, state.clkLow + 3⟩ ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_c_memory, active - adapter.imm_c,
      state.clkLow + 2⟩ ∧
  (active = 1 → adapter.op_a.val < 32 ∧
    state.pc[0].val < 2 ^ 16 ∧ state.pc[1].val < 2 ^ 16 ∧ state.pc[2].val < 2 ^ 16) ∧
  (active = 1 →
    adapter.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
    adapter.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
    adapter.op_c_memory.access_timestamp.prev_low.val < 2 ^ 24)

/-- Shifts constrain the two read gates directly. The prior clock of operand C
is only required on a register read. -/
@[circuit_norm] def ALUTypeReader.ShiftWitnessAccess (state : Circuits.Types.CPUState (ZMod p))
    (adapter : Circuits.Types.ALUTypeReader (ZMod p)) (active : ZMod p) : Prop :=
  adapter.op_a_0 = 0 ∧
  (active - 1) * adapter.imm_c = 0 ∧
  (active - adapter.imm_c = 0 ∨ active - adapter.imm_c = 1) ∧
  (adapter.imm_c * (adapter.op_c_memory.prev_value[0] - adapter.op_c[0]) = 0 ∧
    adapter.imm_c * (adapter.op_c_memory.prev_value[1] - adapter.op_c[1]) = 0 ∧
    adapter.imm_c * (adapter.op_c_memory.prev_value[2] - adapter.op_c[2]) = 0 ∧
    adapter.imm_c * (adapter.op_c_memory.prev_value[3] - adapter.op_c[3]) = 0) ∧
  CPUState.Spec (CPUState.sequential state active) ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_a_memory, active,
      state.clkLow + 4⟩ ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_b_memory, active,
      state.clkLow + 3⟩ ∧
  RegisterAccessCols.Spec
    ⟨adapter.op_c_memory, active - adapter.imm_c,
      state.clkLow + 2⟩ ∧
  (active = 1 → adapter.op_a.val < 32 ∧
    state.pc[0].val < 2 ^ 16 ∧ state.pc[1].val < 2 ^ 16 ∧ state.pc[2].val < 2 ^ 16) ∧
  (active = 1 →
    adapter.op_a_memory.access_timestamp.prev_low.val < 2 ^ 24 ∧
    adapter.op_b_memory.access_timestamp.prev_low.val < 2 ^ 24) ∧
  (active - adapter.imm_c = 1 →
    adapter.op_c_memory.access_timestamp.prev_low.val < 2 ^ 24)

namespace RTypeReader

/-- A disabled row only needs the ordinary destination routing bit. -/
theorem WitnessAccess.padding {state : Circuits.Types.CPUState (ZMod p)}
    {adapter : Circuits.Types.RTypeReader (ZMod p)} (hd : adapter.op_a_0 = 0) :
    WitnessAccess state adapter 0 := by
  exact ⟨hd, fun h => (zero_ne_one h).elim, fun h => (zero_ne_one h).elim,
    fun h => (zero_ne_one h).elim, fun h => (zero_ne_one h).elim,
    fun h => (zero_ne_one h).elim, fun h => (zero_ne_one h).elim⟩

end RTypeReader

namespace ALUTypeReader

variable {state : Circuits.Types.CPUState (ZMod p)}
  {adapter : Circuits.Types.ALUTypeReader (ZMod p)}

/-- Disabled rows provide a zero immediate flag and use the ordinary destination route. -/
theorem WitnessAccess.padding (hd : adapter.op_a_0 = 0) (hi : adapter.imm_c = 0) :
    WitnessAccess state adapter 0 := by
  refine ⟨hd, Or.inl hi, ?_, fun h => (zero_ne_one h).elim, fun h => (zero_ne_one h).elim,
    fun h => (zero_ne_one h).elim, ?_, fun h => (zero_ne_one h).elim,
    fun h => (zero_ne_one h).elim⟩
  · simp [hi]
  · intro h
    rw [hi, sub_zero] at h
    exact (zero_ne_one h).elim

/-- An ordinary ALU witness supplies the clock for operand C even on immediate rows.
A shift only needs that clock when the row reads the register. -/
theorem WitnessAccess.shift {active : ZMod p}
    (w : WitnessAccess state adapter active) (bit : active = 0 ∨ active = 1) :
    ShiftWitnessAccess state adapter active := by
  obtain ⟨hd, hi, hcopy, hs, ha, hb, hc, hpc, hp⟩ := w
  have gate : (active - 1) * adapter.imm_c = 0 ∧
      (active - adapter.imm_c = 0 ∨ active - adapter.imm_c = 1) ∧
      (active - adapter.imm_c = 1 → active = 1) := by
    rcases hi with hi | ⟨hr, hi⟩
    · rw [hi, mul_zero, sub_zero]
      exact ⟨rfl, bit, id⟩
    · rw [hr, hi, sub_self, zero_mul]
      exact ⟨rfl, Or.inl rfl, fun _ => rfl⟩
  exact ⟨hd, gate.1, gate.2.1, hcopy, hs, ha, hb, hc, hpc,
    fun h => ⟨(hp h).1, (hp h).2.1⟩, fun h => (hp (gate.2.2 h)).2.2⟩

end ALUTypeReader

end SP1Clean.Readers
