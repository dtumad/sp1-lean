/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.TypedTime
import SP1Clean.Soundness.FinishedChannels

/-! # Register access times on HALT and syscall rows

The same three assertions at clock offsets four, three and two bound the
timestamps of x5, x10 and x11. Each proof finds the retained assertions in the
actual chip and restricts the Byte-channel guarantees to those assertions.
This uses no Memory balance or assumptions about the register values.
-/

public section

namespace SP1Clean.Soundness

open Air.Flat Circuit
open SP1Clean.Channels (byteChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]

namespace SystemTouches

/-- The three byte-checked timestamp differences, independent of Memory truth. -/
@[expose] def TimestampBounds (state : Circuits.Types.CPUState (ZMod p))
    (a b c : Circuits.Types.RegisterAccessCols (ZMod p)) : Prop :=
  ActiveTimestampBounds a.access_timestamp.prev_low a.access_timestamp.diff_low_limb
      (state.clk_0_16 + state.clk_16_24 * 65536 + 4) ∧
    ActiveTimestampBounds b.access_timestamp.prev_low b.access_timestamp.diff_low_limb
      (state.clk_0_16 + state.clk_16_24 * 65536 + 3) ∧
    ActiveTimestampBounds c.access_timestamp.prev_low c.access_timestamp.diff_low_limb
      (state.clk_0_16 + state.clk_16_24 * 65536 + 2)

end SystemTouches

omit [Fact (2 ^ 25 < p)] in
/-- Restrict the channel guarantee to one physical row of the specified component. -/
private theorem rowBytes {table : Table (ZMod p)} {data : ProverData (ZMod p)}
    {chip : Component (ZMod p)} (component : table.component = chip)
    (sameData : table.data = data) (bytes : table.ChannelGuarantees byteChannel.toRaw)
    {row : Array (ZMod p)} (member : row ∈ table.table) :
    chip.rowOperations.ChannelGuarantees byteChannel.toRaw (Environment.fromArray row data) := by
  have localBytes : table.component.operations.ChannelGuarantees
      byteChannel.toRaw (Environment.fromArray row data) := by
    simpa only [Table.environment, sameData] using bytes row member
  rw [component] at localBytes
  exact (Component.channelGuarantees_iff _ byteChannel.toRaw).mp localBytes

/-- Restrict a row's guarantee to one register access at its actual clock. -/
private theorem accessBounds {ops : Operations (ZMod p)} {env : Environment (ZMod p)}
    {enabled : Expression (ZMod p)} (guarantees : ops.ChannelGuarantees byteChannel.toRaw env)
    (active : Expression.eval env enabled = 1)
    (columns : Circuits.Types.RegisterAccessCols (Expression (ZMod p)))
    (clock : Expression (ZMod p)) (offset : ℕ)
    (member : (⟨offset, (Readers.RegisterAccessCols.circuit (p := p)).toSubcircuit
        offset ⟨columns, enabled, clock⟩⟩ : (n : ℕ) ×' Subcircuit (ZMod p) n) ∈ ops.subcircuits) :
    ActiveTimestampBounds (Expression.eval env columns.access_timestamp.prev_low)
      (Expression.eval env columns.access_timestamp.diff_low_limb) (Expression.eval env clock) :=
  Readers.RegisterAccessCols.bounds_of_byteGuarantees ⟨columns, enabled, clock⟩ offset env
    (channelGuarantees_subcircuit_of_mem byteChannel.toRaw env ops _ member guarantees) active

/-- The HALT component retains the x5, x10 and x11 timestamp checks. -/
theorem haltRow_accessTimestamp_bounds_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = HaltChip.component)
    (sameData : table.data = data)
    (byteGuarantees : table.ChannelGuarantees Channels.byteChannel.toRaw)
    {row : Array (ZMod p)} (rowMem : row ∈ table.table)
    (real : (haltRow data row).is_real = 1) :
    SystemTouches.TimestampBounds (haltRow data row).state
      (haltRow data row).x5_memory (haltRow data row).x10_memory
      (haltRow data row).x11_memory := by
  let input : Var HaltChip.Inputs (ZMod p) := varFromOffset HaltChip.Inputs 0
  have guarantees := rowBytes component sameData byteGuarantees rowMem
  have active : Expression.eval (Environment.fromArray row data) input.is_real = 1 := by
    simpa only [haltRow_eq, input, circuit_norm] using real
  refine ⟨?_, ?_, ?_⟩
  · have checked := accessBounds guarantees active input.x5_memory
      (HaltChip.clkLow input + 4) (size HaltChip.Inputs) (by
        change _ ∈ ((HaltChip.main input).operations (size HaltChip.Inputs)).subcircuits
        simp only [input, HaltChip.main, circuit_norm])
    simpa only [haltRow_eq, input, circuit_norm] using checked
  · have checked := accessBounds guarantees active input.x10_memory
      (HaltChip.clkLow input + 3) (size HaltChip.Inputs) (by
        change _ ∈ ((HaltChip.main input).operations (size HaltChip.Inputs)).subcircuits
        simp only [input, HaltChip.main, circuit_norm])
    simpa only [haltRow_eq, input, circuit_norm] using checked
  · have checked := accessBounds guarantees active input.x11_memory
      (HaltChip.clkLow input + 2) (size HaltChip.Inputs) (by
        change _ ∈ ((HaltChip.main input).operations (size HaltChip.Inputs)).subcircuits
        simp only [input, HaltChip.main, circuit_norm])
    simpa only [haltRow_eq, input, circuit_norm] using checked

/-- Specialize the table-local result to the instruction ensemble. -/
theorem haltRow_accessTimestamp_bounds
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    {row : Array (ZMod p)} (rowMem : row ∈ realHaltRows witness) :
    SystemTouches.TimestampBounds (haltRow witness.data row).state
      (haltRow witness.data row).x5_memory (haltRow witness.data row).x10_memory
      (haltRow witness.data row).x11_memory := by
  obtain ⟨member, real⟩ := mem_realHaltRows witness rowMem
  exact haltRow_accessTimestamp_bounds_of_component (haltTable witness) witness.data
    (haltTable_component witness) (haltTable_data witness)
    ((sp1_finishedChannel_guarantees witness constraints balanced).2 _
      (List.getElem_mem (haltIndex_lt_tablesLength witness))).1 member real

/-- The syscall component retains the x5, x10 and x11 timestamp checks. -/
theorem syscallInstrsRow_accessTimestamp_bounds_of_component
    (table : Table (ZMod p)) (data : ProverData (ZMod p)) (component : table.component = SyscallInstrsChip.component)
    (sameData : table.data = data)
    (byteGuarantees : table.ChannelGuarantees Channels.byteChannel.toRaw)
    {row : Array (ZMod p)} (rowMem : row ∈ table.table)
    (real : (syscallInstrsRow data row).is_real = 1) :
    SystemTouches.TimestampBounds (syscallInstrsRow data row).state
      (syscallInstrsRow data row).op_a_memory (syscallInstrsRow data row).op_b_memory
      (syscallInstrsRow data row).op_c_memory := by
  let input : Var SyscallInstrsChip.Inputs (ZMod p) := varFromOffset SyscallInstrsChip.Inputs 0
  have guarantees := rowBytes component sameData byteGuarantees rowMem
  have active : Expression.eval (Environment.fromArray row data) input.is_real = 1 := by
    simpa only [syscallInstrsRow_eq, input, circuit_norm] using real
  refine ⟨?_, ?_, ?_⟩
  · have checked := accessBounds guarantees active input.op_a_memory
      (SyscallInstrsChip.clkLowVar input + 4) (size SyscallInstrsChip.Inputs) (by
        change _ ∈ ((SyscallInstrsChip.main input).operations (size SyscallInstrsChip.Inputs)).subcircuits
        simp only [input, SyscallInstrsChip.main, circuit_norm])
    simpa only [syscallInstrsRow_eq, input, circuit_norm] using checked
  · have checked := accessBounds guarantees active input.op_b_memory
      (SyscallInstrsChip.clkLowVar input + 3) (size SyscallInstrsChip.Inputs) (by
        change _ ∈ ((SyscallInstrsChip.main input).operations (size SyscallInstrsChip.Inputs)).subcircuits
        simp only [input, SyscallInstrsChip.main, circuit_norm])
    simpa only [syscallInstrsRow_eq, input, circuit_norm] using checked
  · have checked := accessBounds guarantees active input.op_c_memory
      (SyscallInstrsChip.clkLowVar input + 2) (size SyscallInstrsChip.Inputs) (by
        change _ ∈ ((SyscallInstrsChip.main input).operations (size SyscallInstrsChip.Inputs)).subcircuits
        simp only [input, SyscallInstrsChip.main, circuit_norm])
    simpa only [syscallInstrsRow_eq, input, circuit_norm] using checked

/-- Specialize the table-local result to the instruction ensemble. -/
theorem syscallInstrsRow_accessTimestamp_bounds
    (witness : EnsembleWitness (sp1Ensemble (p := p)))
    (constraints : witness.Constraints) (balanced : witness.BalancedChannels)
    {row : Array (ZMod p)} (rowMem : row ∈ realSyscallInstrsRows witness) :
    SystemTouches.TimestampBounds (syscallInstrsRow witness.data row).state
      (syscallInstrsRow witness.data row).op_a_memory (syscallInstrsRow witness.data row).op_b_memory
      (syscallInstrsRow witness.data row).op_c_memory := by
  obtain ⟨member, real⟩ := mem_realSyscallInstrsRows witness rowMem
  exact syscallInstrsRow_accessTimestamp_bounds_of_component (syscallInstrsTable witness) witness.data
    (syscallInstrsTable_component witness) (syscallInstrsTable_data witness)
    ((sp1_finishedChannel_guarantees witness constraints balanced).2 _
      (List.getElem_mem (syscallInstrsIndex_lt_tablesLength witness))).1 member real

end SP1Clean.Soundness
