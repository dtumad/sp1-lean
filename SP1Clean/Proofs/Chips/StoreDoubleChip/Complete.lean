module

public import SP1Clean.FormalModel.TraceGen.InstructionRegistry
public import SP1Clean.FormalModel.TraceGen.InstructionCompiler
public import SP1Clean.FormalModel.TraceGen.Memory
public import SP1Clean.Proofs.Chips.StoreDoubleChip.Formal
import SP1Clean.Proofs.Chips.MemoryPadding

/-! # StoreDouble instruction inputs

SD writes the entire eight-byte cell from the immutable `rs2` read.
`MemoryEvent.WellFormedStore` and eight-byte alignment supply the address facts.
-/

public section

open Clean

namespace SP1Clean.TraceGen

variable {p : ℕ}

/-- The `StoreDouble` chip's committed input row for one event — a **real** row (`is_real = 1`).
Four fields and no computed column: the stored word is the `rs2` read value the adapter block
already carries. -/
@[expose] def MemoryEvent.toStoreDoubleInputs (e : MemoryEvent) : StoreDoubleChip.Inputs (ZMod p) where
  is_real := 1
  state := cpuStateCols e.clk e.pc
  adapter := iTypeReaderCols e.toITypeEvent
  memory_access := memoryAccessCols e.prevMem e.prevTsMem (e.clk + 1)

end SP1Clean.TraceGen

namespace SP1Clean.StoreDoubleChip

open SP1Clean.TraceGen

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-! ## The chip's honest-prover contract on a built row -/

/-- **A well-formed, 8-byte-aligned store trace event builds a row the honest prover can
complete.** `halign` is the per-instruction alignment fact (see `MemoryEvent.Aligned`). -/
theorem proverAssumptions_of_event {e : MemoryEvent} (h : e.WellFormedStore) (halign : e.Aligned 8)
    (data : ProverData (ZMod p)) (hint : ProverHint (ZMod p)) :
    ProverAssumptions (e.toStoreDoubleInputs (p := p)) data hint := by
  have hp : 2 ^ 24 < p := Fact.out
  have haddr64 : (Word.toNat (e.toStoreDoubleInputs (p := p)).op_b_val
      + Word.toNat (e.toStoreDoubleInputs (p := p)).op_c_imm) % 2 ^ 64 = e.addr :=
    addr_eq h.b_lt h.imm_lt
  have haddr48 : (Word.toNat (e.toStoreDoubleInputs (p := p)).op_b_val
      + Word.toNat (e.toStoreDoubleInputs (p := p)).op_c_imm) % 2 ^ 48 = e.addr := by
    rw [← Nat.mod_mod_of_dvd _ (show (2 : ℕ) ^ 48 ∣ 2 ^ 64 from by norm_num), haddr64,
      Nat.mod_eq_of_lt h.addr_lt]
  refine ⟨Word.isU64_ofNat _, Word.isU64_ofNat _, ?_, ?_, ?_, Or.inr rfl,
    cpuState_spec e.clk e.pc h.clk_mod _ _ _,
    memoryAccess_spec h.clk_mod h.clk_lt h.prevTsMem_lt,
    iTypeReaderImmutable_spec h.clk_mod h.opA_lt h.prevA_x0 h.prevTsA_lt h.prevTsB_lt _ _ _ _,
    fun _ => ⟨iTypeReaderCols_op_a_val_lt h.opA_lt, (cpuStateCols_pc_val_lt e.clk e.pc).1,
      (cpuStateCols_pc_val_lt e.clk e.pc).2.1, (cpuStateCols_pc_val_lt e.clk e.pc).2.2⟩⟩
  -- the address fits in 48 bits, is above the reserved page, and is 8-byte aligned
  · rw [haddr64]; exact h.addr_lt
  · intro _
    rw [haddr48]; exact h.addr_ge
  · rw [haddr48]; exact halign

/-- The registered event encoder and padding row satisfy the chip's prover contract. -/
@[expose, reducible] def compiler :
    InstructionCompiler (InstructionChipId.Valid .storeDouble) (ProverAssumptions (p := p)) where
  active := MemoryEvent.toStoreDoubleInputs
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

end SP1Clean.StoreDoubleChip
