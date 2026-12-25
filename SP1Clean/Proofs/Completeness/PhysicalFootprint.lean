module

public import SP1Clean.Proofs.Completeness.Assembly
public import ToClean.Air.Footprint
public import SP1Clean.Semantics.Resources.ResourceLimits

/-! # Exact construction costs of the ordinary trace compiler

The existing semantic event buckets and provider occurrence lists determine every physical height.
The Halt table has its required padding row and SyscallInstrs is empty in this constructor.
Actual circuit interaction widths then give an exact cost for every channel. Mixed execution
uses a separate inventory including the host tables.
-/

public section

open Clean hiding Table

namespace SP1Clean.Soundness.SupportedCoreTraceWitness
open Air.Flat TraceGen Semantics

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 25 < p)]
variable (trace : SupportedCoreTraceWitness p)

/-- Every instruction bucket builds exactly one row per event, with no hidden padding. -/
theorem instructionTableFor_length (id : InstructionChipId) :
    (trace.instructionTableFor id).length = (trace.instructionEvents id).length := by
  simp only [instructionTableFor, Table.build_length, instructionInputsFor_length]

/-- Provider demand, including all refresh/boundary occurrences, gives the exact built height. -/
theorem providerTableFor_length (id : ProviderTableId) :
    (trace.providerTableFor id).length = trace.providerHeight id := by
  simp only [providerTableFor, Table.build_length, providerInputsFor_length]

/-- Exact physical heights from event/occurrence inputs. The public verifier allocates no table. -/
@[expose] def physicalHeights : List ℕ :=
  InstructionChipId.all.map (fun id => (trace.instructionEvents id).length) ++
    ProviderTableId.all.map trace.providerHeight

/-- Exact channel demand, including every actual public-verifier interaction and physical row. -/
@[expose] noncomputable def channelDemand (channel : RawChannel (ZMod p)) : ℕ :=
  ((sp1Ensemble (p := p)).verifierOperations.interactionsWith channel).length +
    (InstructionChipId.all.map fun id =>
      (trace.instructionEvents id).length * (supportedChipFor (p := p) id).table.channelWidth channel).sum +
    (ProviderTableId.all.map fun id =>
      trace.providerHeight id * (Soundness.providerTableFor (p := p) id).channelWidth channel).sum

/-- Clean preserves both the circuit and every physical row when installing the derived data. -/
private theorem witness_map_cost (cost : Component (ZMod p) → ℕ → ℕ) :
    trace.witness.tables.map (fun t => cost t.component t.length) =
      trace.tables.map (fun t => cost t.component t.length) := by
  have same : trace.witness.tables.map (fun t => (t.component, t.table)) =
      trace.tables.map (fun t => (t.component, t.table)) := by
    rw [witness_tables, withDerivedData_map]
  simpa only [List.map_map, Function.comp_def, Table.length] using
    congrArg (List.map fun t : Component (ZMod p) × List (Array (ZMod p)) => cost t.1 t.2.length) same

/-- Constructing row cells leaves the event-derived physical heights unchanged. -/
theorem physicalHeights_eq : trace.physicalHeights = trace.witness.heights := by
  rw [EnsembleWitness.heights, trace.witness_map_cost (fun _ height => height)]
  simp only [tables, instructionTables, providerTables, List.map_append, List.map_map, Function.comp_def, physicalHeights,
    instructionTableFor_length, providerTableFor_length]

/-- Construction costs are exactly the complete ledger lengths, for every raw channel. -/
theorem channelDemand_eq (channel : RawChannel (ZMod p)) :
    trace.channelDemand channel = trace.witness.channelOccurrences channel := by
  rw [EnsembleWitness.channelOccurrences_eq,
    trace.witness_map_cost (fun c height => height * c.channelWidth channel)]
  simp only [tables, instructionTables, providerTables, List.map_append,
    List.map_map, Function.comp_def, List.sum_append, instructionTableFor_length, providerTableFor_length,
    instructionTableFor_component, providerTableFor_component, channelDemand, Nat.add_assoc]

/-- The event and provider lists include all refreshes and any canonical provider closure. -/
theorem physicalFits_iff (limits : ResourceLimits) :
    trace.witness.PhysicalFits limits.tableRows limits.channelOccurrences ↔
      (∀ height ∈ trace.physicalHeights, height ≤ limits.tableRows) ∧
        ∀ channel ∈ (sp1Ensemble (p := p)).channels, trace.channelDemand channel ≤ limits.channelOccurrences := by
  simp only [EnsembleWitness.PhysicalFits, physicalHeights_eq, channelDemand_eq]

/-- The exact construction demand characterizes Clean's all-channel capacity check. -/
theorem channelCapacity_iff : trace.witness.ChannelCapacity p ↔
    ∀ channel ∈ (sp1Ensemble (p := p)).channels, trace.channelDemand channel < p := by
  simp only [EnsembleWitness.ChannelCapacity, channelDemand_eq]

end SP1Clean.Soundness.SupportedCoreTraceWitness
