module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.LoadDoubleChip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # LoadDouble instruction inputs

An eight-byte-aligned LD reads the entire memory cell. The active selector
and the shared state, register and memory columns determine the input row.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `LoadDouble` chip's committed input row for one event — a **real** row (`is_real = 1`). -/
@[expose] def MemoryEvent.toLoadDoubleInputs (e : MemoryEvent) : LoadDoubleChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)

end SP1Clean.TraceGen

namespace SP1Clean.LoadDoubleChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- **A well-formed, 8-byte-aligned memory trace event builds a row the honest prover can
complete.** `halign` is the per-instruction alignment fact (see `MemoryEvent.Aligned`); everything
else is `MemoryEvent.WellFormed` through the three shared discharges. -/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormed) (halign : e.Aligned 8)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toLoadDoubleInputs (p := p)) data hint := by
  have hi := h.toITypeWellFormed
  have haddr64 : (Word.toNat (e.toLoadDoubleInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadDoubleInputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr := addr_eq hi.b_lt hi.imm_lt
  have haddr48 : (Word.toNat (e.toLoadDoubleInputs (p := p)).op_b_val
      + Word.toNat (e.toLoadDoubleInputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, Word.isU64_ofNat _, Or.inr rfl,
    iTypeReaderCols_op_a_0_eq_zero hi.opA_ne_zero,
    cpuState_spec e.clk e.pc hi.clk_mod _ _ _,
    memoryAccess_spec hi.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReader_spec hi _ _ _ _ _ _ _ _⟩
  · rw [haddr64]; exact h.addr_lt
  · intro _
    rw [haddr48]; exact h.addr_ge
  · rw [haddr48]; exact halign

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .loadDouble) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toLoadDoubleInputs
  padding :=
    { is_real := 0
      state := zeroCPUStateCols
      adapter := zeroITypeReaderCols
      memory_access := zeroMemoryAccessCols }
  active_valid _ valid := proverAssumptions_of_event valid.1 valid.2
  padding_valid := by
    intro data hint
    unfold ProverAssumptions Inputs.op_b_val Inputs.op_c_imm
    memory_padding

end SP1Clean.LoadDoubleChip
