module

public import SP1Clean.Export.OrderedMemoryGapInstallation
public import SP1Clean.Proofs.Completeness.OrderedMemoryGapExecution

/-! # Exact funding at the installed native Memory positions

The two physical boundary trios use the same register and RAM heights. On a native
execution the full shard's gap publications fund the compiled quiet openings, with
each physical occurrence counted at the actual field characteristic.
-/

public section

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Circuit Air.Flat TraceGen Semantics Soundness Machine FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary OrderedMemoryGapProviders

variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] NativeShard.assembly assembly

/-- The exact register and RAM heights appear in both boundary trios. All subsequent
heights are those of the supplied native shard witness. -/
theorem install_heights (w : EnsembleWitness (NativeShard.assembly ctx))
    (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) (openings : List (QuietOpening.Inputs SP1Field)) :
    let reg := WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == false)).length
    let ram := WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == true)).length
    (install ctx w rows data fits openings).heights = [reg,ram,1,reg,ram,1] ++ w.heights.drop 6 := by
  intro reg ram
  let s := ctx.source.sail.memorySnapshot
  have one (kind : Bool) : (fundedInitial s kind rows data (fits kind) (openingEdges openings)).length =
      WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == kind)).length := by
    change (List.map _ (initialTable s kind rows data (fits kind)).table).length = _
    rw [List.length_map,initialTable_length]
  have heads : (gapTables s rows data fits openings).map Table.length = [reg,ram,1] := by
    simp only [gapTables,List.map_cons,List.map_nil,one]
    rfl
  have counts := congrArg (List.map List.length) (install_arrays ctx w rows data fits openings)
  change (install ctx w rows data fits openings).tables.map Table.length = _
  simp only [List.map_map] at counts
  change (install ctx w rows data fits openings).tables.map Table.length =
    (gapTables s rows data fits openings ++ (finalTables rows data fits ++ w.tables.drop 6)).map Table.length at counts
  rw [counts,List.map_append,List.map_append,heads,finalTables_heights,List.map_drop]
  rfl

/-- The genuine physical gap ledger in the complete shard, joined to the generated
opening table, passes signed balance, the verifier's numeric field check, and Clean's
occurrence-matching contract on every native mixed execution. -/
theorem compiled (w : EnsembleWitness (NativeShard.assembly ctx)) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial
      ctx.source.realize events = some mixed)
    {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let s := ctx.source.sail.memorySnapshot
    let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let requests := registerRequests (!batch.isEmpty)
    let rows := terminals s stream requests data hint
    let openings := QuietOpening.inputs s.memory (QuietWordIntervals.touchedCells stream) (rows.map Terminal.key).toArray batch
    let fits := fun ram => terminal_count_fit ram s stream requests (MixedMemoryHistory.addresses_in_layout run routed).canonical data hint
    let witness := install ctx w rows data fits openings
    ∃ h : WitnessGeneration.demandHeight openings.length ≤ UInt64.size,
      let quiet := QuietOpening.table s.memory openings data h
      let ledger := witness.interactionsWith OrderedMemoryGap.channel.toRaw ++ quiet.interactionsWith OrderedMemoryGap.channel.toRaw
      quiet.Constraints ∧ quiet.Guarantees ∧ ledger.length = gapCost rows openings.length ∧
        LogUpBalanced ledger ∧ (Balance.logUp (F := SP1Field)).fits ledger.length ∧ BalancedInteractions ledger := by
  intro s stream batch requests rows openings fits witness
  obtain ⟨h,verified,count,signed,bounded,matched⟩ := compiled_gaps run routed collected data hint
  refine ⟨h,?_⟩
  intro quiet ledger
  have valid := verified quiet (List.mem_append_right _ List.mem_cons_self)
  have same : ledger = (gapTables s rows data fits openings ++ [quiet]).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) := by
    simp only [ledger,witness,s,install_ledger,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact ⟨valid.1,valid.2,same ▸ count,same ▸ signed,same ▸ bounded,same ▸ matched⟩

end SP1Clean.Export.NativeShard.OrderedGaps
