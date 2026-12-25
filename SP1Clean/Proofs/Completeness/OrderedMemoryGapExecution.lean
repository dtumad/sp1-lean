module

public import SP1Clean.Proofs.Completeness.OrderedMemoryGapCapacity
public import SP1Clean.Proofs.Completeness.WriteQuietBatch

/-! # Funding the complete gap ledger of a real mixed execution

The same compiler run fixes the sorted source inventory and every quiet opening. The
canonical three source tables and the padded quiet-opening table satisfy their complete
local checks and close their shared rank channel at the actual generated heights.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.SparseBoundary

open Circuit Air.Flat Semantics Machine TraceGen Soundness FormalModel.Shard

/-- Real routed and observed mixed execution supplies all physical rows on the gap
channel, with both ends of each message authenticated at full limb width. -/
theorem compiled_gaps {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime image) image.program source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let s := source.sail.memorySnapshot
    let stream := MixedMemoryHistory.stream image source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let requests := registerRequests (!batch.isEmpty)
    let ts := terminals s stream requests data hint
    let inputs := QuietOpening.inputs source.sail.memory (QuietWordIntervals.touchedCells stream)
      (ts.map Terminal.key).toArray batch
    let fit := fun ram => terminal_count_fit ram s stream requests (MixedMemoryHistory.addresses_in_layout run routed).canonical data hint
    let sources := gapTables s ts data fit inputs
    ∃ h : WitnessGeneration.demandHeight inputs.length ≤ UInt64.size,
      let tables := sources ++ [QuietOpening.table source.sail.memory inputs data h]
      let ledger := tables.flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw)
      (∀ t ∈ tables, t.Constraints ∧ t.Guarantees) ∧ ledger.length = gapCost ts inputs.length ∧
        LogUpBalanced ledger ∧ (Balance.logUp (F := SP1Field)).fits ledger.length ∧ BalancedInteractions ledger := by
  intro s stream batch requests ts inputs fit sources
  obtain ⟨h,height,checked,guaranteed,_,real⟩ := QuietOpening.compiled_table run routed collected data hint
  refine ⟨h,?_⟩
  intro tables ledger
  have layout := MixedMemoryHistory.addresses_in_layout run routed
  have ordered := terminals_ordered s stream requests layout.canonical data hint
  have valid := terminals_valid s stream requests layout data hint
  have count : ledger.length = gapCost ts inputs.length := by
    simpa only [ledger,tables,sources,s,SailSnapshot.memorySnapshot,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      gapTables_cost s ts data fit inputs h
  have signed : LogUpBalanced ledger := by
    simpa only [ledger,tables,sources,s,SailSnapshot.memorySnapshot,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      gapTables_balanced s ts ordered (fun r m => (valid r m).key_lt) data fit inputs h real
  have fits : (Balance.logUp (F := SP1Field)).fits ledger.length := by
    simpa only [Balance.logUp,decide_eq_true_eq,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n,count] using
      gapCost_lt run routed (!batch.isEmpty) data hint inputs.length height
  refine ⟨?_,count,signed,fits,Balance.logUp.balancedInteractions_of_balanced _ fits signed⟩
  intro t inside
  rcases List.mem_append.mp inside with own | last
  · exact gapTables_valid s ts ordered valid data fit inputs t own
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨checked,guaranteed⟩

end SP1Clean.WriteProbe.SparseBoundary
