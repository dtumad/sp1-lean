module

public import SP1Clean.Export.WriteSparseByteCapacity
import SP1Clean.Export.InstalledObservationPreset

/-! # Exact Byte widths of the remaining original supervisor clients

The only live Byte clients after instruction fetch, sparse RAM and HINT_READ are the
register and order boundaries, clock refreshes, HALT, commitment lanes and ordinary
observation. The fixed providers and unused host roles have no Byte occurrences.
-/

public section

open Clean

namespace SP1Clean.Export.OriginalResidualByteWidths
open Circuit Air.Flat Machine Semantics Soundness TraceGen WriteProbe.AccessInventory
open WriteSparseByteCapacity (onByte silent_sites word_sites add_sites compare_sites)

/-- Number of literal Byte sites in a component row, including guarded occurrences. -/
@[expose] def sites (c : Component SP1Field) := c.rowOperations.interactions.countP onByte

private theorem unused (c : Component SP1Field) (absent : c.circuit.channels.all (fun ch => ch.name != "SP1Byte") = true) :
    sites c = 0 := silent_sites c.circuit.base absent _ _

private theorem clock (i : Var ClockOrder.Inputs SP1Field) (n : ℕ) :
    ((ClockOrder.circuit.main i).operations n).interactions.countP onByte = 0 := silent_sites ClockOrder.circuit.base (by rfl) i n

private theorem bound (b : ℕ) (fit : b < 2^64) (i : Var BoundedWord.Inputs SP1Field) (n : ℕ) :
    (((BoundedWord.circuit b fit).main i).operations n).interactions.countP onByte = 1 := by
  simp only [BoundedWord.circuit,BoundedWord.main,circuit_norm,FormalAssertion.toSubcircuit_interactions,List.countP_append,word_sites,compare_sites]

/-- Every commitment lane has five sites at its own padded height; the two bank terminals are silent. -/
theorem bank (d : Bool) (slot : HostCommitBank.Index) :
    sites (WriteMixedHostTables.component (.bank d slot)) = if slot.isSome then 5 else 0 := by
  cases slot with
  | none => apply unused; cases d <;> rfl
  | some slot =>
    change (((Guarded.main (HostCommitChip.activeCircuit d slot) inferInstance (varFromOffset HostCommitChip.RowInput 0)).operations
      (size HostCommitChip.RowInput)).interactions.countP onByte) = 5
    rw [Guarded.main_interactions,List.countP_map]
    have u16 (i : Var U16toU8OperationSafe.Inputs SP1Field) (n : ℕ) :
        ((U16toU8OperationSafe.circuit.main i).operations n).interactions.countP onByte = 4 := by
      simp only [U16toU8OperationSafe.circuit,U16toU8OperationSafe.main,circuit_norm]
      rfl
    change (((HostCommitChip.activeCircuit d slot).main _).operations _).interactions.countP onByte = 5
    cases d <;> simp only [HostCommitChip.activeCircuit,HostCommitChip.main,circuit_norm,FormalAssertion.toSubcircuit_interactions,
      GeneralFormalCircuit.toSubcircuit_interactions,List.countP_append,Gadgets.Equality.main,clock,bound,u16] <;> rfl

/-- Only the active ordinary observation table in the four-role block reads Byte. -/
theorem observation (i : Fin 4) :
    sites (WriteMixedHostTables.component (.observation i)) = if i = 0 then 4 else 0 := by
  fin_cases i
  · change (((Guarded.main SP1Clean.OrdinaryObservation.circuit inferInstance (varFromOffset SP1Clean.OrdinaryObservation.RowInput 0)).operations
      (size SP1Clean.OrdinaryObservation.RowInput)).interactions.countP onByte) = 4
    rw [Guarded.main_interactions,List.countP_map]
    change ((SP1Clean.OrdinaryObservation.circuit.main _).operations _).interactions.countP onByte = 4
    simp only [SP1Clean.OrdinaryObservation.circuit,SP1Clean.OrdinaryObservation.main,circuit_norm,
      GeneralFormalCircuit.toSubcircuit_interactions,FormalAssertion.toSubcircuit_interactions,List.countP_append,clock,word_sites,add_sites]
    rfl
  all_goals apply unused; rfl

/-- All fixed supervisor resources other than the accounted-for final RAM checker are Byte-silent. -/
theorem fixed (image : ProgramImage) (source target : ExecutionSnapshot) (id : WriteMixedFixedResources.Index) (other : id ≠ .check true) :
    sites (WriteMixedFixedResources.component image source target id) = 0 := by
  rcases id with _ | (_|_) | (_|_) | (_|_) | (_|_) | (_|_)
  all_goals first | contradiction | apply unused
  · change ((FixedProgramProvider.Preprocessed.circuit (p := SP1Prime) image).channels.all _) = true
    rw [FixedProgramProvider.Preprocessed.circuit_channels]
    rfl
  · change ((source.sail.memorySnapshot.registerTable (p := SP1Prime)).provider.channels.all _) = true
    simp only [GeneralFormalCircuit.channels,StaticTable.provider,circuit_norm,MemorySnapshot.registerTable,StaticTable.channel,StaticTable.ofRows]
    rfl
  · rfl
  · change (((WritePermissionProvider.circuit (p := SP1Prime) image).channels).all _) = true
    simp only [GeneralFormalCircuit.channels,WritePermissionProvider.circuit,Guarded.circuit_channelsWithGuarantees,
      Guarded.circuit_channelsWithRequirements,WritePermissionProvider.activeCircuit,circuit_norm,
      StaticTable.channel,ProgramImage.writePermissionTable,StaticTable.ofRows]
    rfl
  · change (image.writePermissionTable (p := SP1Prime)).provider.channels.all _ = true
    simp only [GeneralFormalCircuit.channels,StaticTable.provider,circuit_norm,ProgramImage.writePermissionTable,StaticTable.ofRows]
    rfl
  all_goals rfl

/-- The two original refresh rows each issue six Byte lookups. -/
theorem refresh : sites (original .refresh) = 6 ∧ sites (WriteMixedControlTables.component .stateBump) = 6 := ⟨rfl,rfl⟩

/-- Clock padding and actual HALT are separate tables of respective widths eight and one. -/
theorem halt : sites (WriteMixedControlTables.component .haltPadding) = 8 ∧ sites (WriteMixedControlTables.component .halt) = 1 := by
  constructor
  · change (((HaltPaddingChip.main (varFromOffset HaltChip.Inputs 0)).operations (size HaltChip.Inputs)).interactions.countP onByte) = 8
    simp only [HaltPaddingChip.main,HaltChip.circuit,HaltChip.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,
      FormalAssertion.toSubcircuit_interactions,Readers.RegisterAccessCols.circuit,Readers.RegisterAccessCols.main,
      Readers.RegisterAccessTimestamp.circuit,Readers.RegisterAccessTimestamp.main,Readers.CPUState.circuit,Readers.CPUState.main]
    rfl
  · change (((HostHaltChip.main (varFromOffset HostHaltChip.Inputs 0)).operations (size HostHaltChip.Inputs)).interactions.countP onByte) = 1
    simp only [HostHaltChip.main,circuit_norm,GeneralFormalCircuit.toSubcircuit_interactions,FormalAssertion.toSubcircuit_interactions,
      List.countP_append,Gadgets.Equality.main,bound]
    rfl

/-- The no-op receiver and both HINT_LEN cases do not use the Byte channel. -/
theorem other_control : sites (WriteMixedControlTables.component .noop) = 0 ∧
    ∀ b, sites (WriteMixedControlTables.component (.hintLength b)) = 0 :=
  ⟨unused _ (by rfl),fun b => by cases b <;> apply unused <;> rfl⟩

end SP1Clean.Export.OriginalResidualByteWidths
