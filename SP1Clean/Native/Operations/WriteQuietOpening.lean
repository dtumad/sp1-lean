module

public import SP1Clean.FormalModel.Contracts.OrderedMemoryGap
public import SP1Clean.Native.Operations.WriteQuietRange
public import ToClean.Air.StaticProvider
import ToClean.Circuit.EmittedInteraction

/-! # Funding genuine WRITE versions from untouched memory

A physical opening consumes both the fixed word and an edge from the ordered Memory
inventory. It may supply repeated probes anywhere in their checked intersection.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.QuietOpening

open Circuit Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)]

/-- Checked clipping inputs and the number of queries of exactly this version. -/
abbrev Inputs := ProvablePair QuietRange.Inputs field

/-- The fixed source membership used only by the native read-only observer. -/
@[expose] def source (memory : ByteMemory) := memory.wordTable (p := p) (2^45) "sp1.native.write_source_words"

/-- Every active opening pays one fixed-source read and one ordered-gap read. -/
@[expose] def main (memory : ByteMemory) (r : Var Inputs (ZMod p)) : Circuit (ZMod p) Unit := do
  (source memory).channel.pull ⟨r.1.source, 1⟩
  OrderedMemoryGap.channel.pull (r.1.previous, r.1.current)
  assertion QuietRange.circuit r.1
  versionChannel.emit r.2 r.1.version

instance elaborated (memory : ByteMemory) : ElaboratedCircuit (ZMod p) Inputs unit (main memory) := by
  elaborate_circuit

/-- Both physical reads share their actual fields with the word version and the rank checks. -/
@[expose] def circuit (memory : ByteMemory) : GeneralFormalCircuit (ZMod p) Inputs unit where
  name := "sp1.native.write_quiet_opening"
  main := main memory
  elaborated := elaborated memory
  channelsWithRequirements := [versionChannel.toRaw]
  Spec r _ _ := (source memory).Spec r.1.source ∧ QuietRange.Spec r.1
  ProverAssumptions r _ _ := (source memory).Spec r.1.source ∧ QuietRange.Spec r.1 ∧
    Word.isU64 r.1.previous ∧ Word.isU64 r.1.current
  computableWitnesses := by computable_witnesses [QuietRange.Inputs.version]
  soundness := by
    circuit_proof_start [StaticTable.channel,OrderedMemoryGap.channel,versionChannel,QuietRange.circuit]
    subst input
    obtain ⟨member,clipped⟩ := h_holds
    have bounds := memory.wordTable_bounds _ _ member
    exact ⟨member,(clipped ⟨bounds.1,bounds.2.1⟩).1⟩
  completeness := by
    circuit_proof_start [StaticTable.channel,OrderedMemoryGap.channel,versionChannel,QuietRange.circuit]
    subst input
    obtain ⟨member,clipped,previous,current⟩ := h_assumptions
    have bounds := memory.wordTable_bounds _ _ member
    exact ⟨member,⟨bounds.1,bounds.2.1⟩,clipped,previous,current⟩

end SP1Clean.WriteProbe.QuietOpening
