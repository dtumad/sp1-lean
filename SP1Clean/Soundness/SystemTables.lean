/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.SP1Ensemble
public import ToClean.Air.TableSlot

/-! # The system tables of the native ensemble

MemoryBump and StateBump refresh records. Halt and SyscallInstrs mediate
the public exit. Each table is selected from the complete witness by the
same typed slot that identifies its circuit in the provider registry.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness

open Air.Flat Circuit

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 24 < p)]

/-- Move a registered provider across the instruction prefix. -/
@[expose] def providerTableSlot (position : Fin ProviderTableId.all.length) :
    TableSlot (sp1Ensemble (p := p)).tables (providerTableFor ProviderTableId.all[position]) :=
  let provider : TableSlot (sp1ProviderTables (p := p)) (providerTableFor ProviderTableId.all[position]) :=
    ⟨⟨position.val, by simpa only [sp1ProviderTables, List.length_map] using position.isLt⟩,
      by simp only [sp1ProviderTables, Fin.getElem_fin, List.getElem_map]⟩
  provider.appendRight sp1Tables

/-- First provider position that can emit State messages, in the complete witness. -/
@[expose] def stateBumpIndex : ℕ := instructionTableCount + stateSilentProviderTableCount

/-- The registered MemoryBump circuit and its physical position. -/
@[expose] def memoryBumpTableSlot :
    TableSlot (sp1Ensemble (p := p)).tables MemoryBumpChip.component :=
  providerTableSlot ⟨nonBumpProviderTableCount, by decide⟩

/-- Select the MemoryBump table with the full ensemble's prover data. -/
@[expose] noncomputable def memoryBumpTable
    (witness : EnsembleWitness (sp1Ensemble (p := p))) : Table (ZMod p) :=
  memoryBumpTableSlot.table witness

@[simp] theorem memoryBumpTable_data (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (memoryBumpTable witness).data = witness.data :=
  witness.same_data _ (memoryBumpTableSlot.table_mem witness)

theorem memoryBumpTable_component (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (memoryBumpTable witness).component = MemoryBumpChip.component :=
  memoryBumpTableSlot.table_component witness

/-- The registered StateBump circuit and its physical position. -/
@[expose] def stateBumpTableSlot :
    TableSlot (sp1Ensemble (p := p)).tables StateBumpChip.component :=
  providerTableSlot ⟨stateSilentProviderTableCount, by decide⟩

/-- Select the StateBump table with the full ensemble's prover data. -/
@[expose] noncomputable def stateBumpTable
    (witness : EnsembleWitness (sp1Ensemble (p := p))) : Table (ZMod p) :=
  stateBumpTableSlot.table witness

@[simp] theorem stateBumpTable_data (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (stateBumpTable witness).data = witness.data :=
  witness.same_data _ (stateBumpTableSlot.table_mem witness)

theorem stateBumpTable_component (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (stateBumpTable witness).component = StateBumpChip.component :=
  stateBumpTableSlot.table_component witness

/-- The registered Halt circuit and its physical position. -/
@[expose] def haltTableSlot :
    TableSlot (sp1Ensemble (p := p)).tables HaltChip.component :=
  providerTableSlot ⟨stateSilentProviderTableCount + 1, by decide⟩

/-- Select the Halt table with the full ensemble's prover data. -/
@[expose] noncomputable def haltTable
    (witness : EnsembleWitness (sp1Ensemble (p := p))) : Table (ZMod p) :=
  haltTableSlot.table witness

@[simp] theorem haltTable_data (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (haltTable witness).data = witness.data :=
  witness.same_data _ (haltTableSlot.table_mem witness)

theorem haltTable_component (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (haltTable witness).component = HaltChip.component :=
  haltTableSlot.table_component witness

/-- The registered SyscallInstrs circuit and its physical position. -/
@[expose] def syscallInstrsTableSlot :
    TableSlot (sp1Ensemble (p := p)).tables SyscallInstrsChip.component :=
  providerTableSlot syscallProviderIndex

/-- Select the SyscallInstrs table with the full ensemble's prover data. -/
@[expose] noncomputable def syscallInstrsTable
    (witness : EnsembleWitness (sp1Ensemble (p := p))) : Table (ZMod p) :=
  syscallInstrsTableSlot.table witness

@[simp] theorem syscallInstrsTable_data (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (syscallInstrsTable witness).data = witness.data :=
  witness.same_data _ (syscallInstrsTableSlot.table_mem witness)

theorem syscallInstrsTable_component (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    (syscallInstrsTable witness).component = SyscallInstrsChip.component :=
  syscallInstrsTableSlot.table_component witness

/-- The last three providers are the only providers that can interact with State. -/
theorem tables_drop_stateBumpIndex (witness : EnsembleWitness (sp1Ensemble (p := p))) :
    witness.tables.drop stateBumpIndex =
      [stateBumpTable witness, haltTable witness, syscallInstrsTable witness] := by
  have length : witness.tables.length = stateBumpIndex + 3 := by
    rw [← witness.same_length]
    rfl
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  rfl

end SP1Clean.Soundness
