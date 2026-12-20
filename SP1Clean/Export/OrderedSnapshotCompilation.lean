module

public import SP1Clean.Export.OrderedSnapshotClients
public import SP1Clean.Export.OrderedMemoryGapFunding

/-! # The native Memory boundaries and their six fixed snapshot clients

An original WRITE packet requires at most the x12 boundary key in addition to the
original Memory history. The source initializer, published finalizer and final target
checker are compiled with this same key list, while both endpoint membership banks
are counted from their actual physical clients.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Circuit Air.Flat TraceGen Semantics Soundness Machine FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary

variable (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx))
attribute [local irreducible] NativeShard.assembly assembly

/-- Populate all twelve affected slots from the packet's actual length demand and the
original sorted Memory stream, then fund the gaps used by the compiled quiet openings. -/
@[expose] noncomputable def withSnapshots : EnsembleWitness (assembly ctx) :=
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  let keys := registerRequests (!batch.isEmpty)
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let ts := terminals ctx.source.sail.memorySnapshot stream keys data hint
  let openings := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (ts.map Terminal.key).toArray batch
  let fits := fun ram => terminal_count_fit ram ctx.source.sail.memorySnapshot stream keys (MixedMemoryHistory.canonical run routed) data hint
  install ctx (SnapshotClients.install ctx run routed data hint keys w) ts data fits openings

theorem withSnapshots_publicInput : (withSnapshots ctx run routed data hint packets w).publicInput = w.publicInput := by
  simp only [withSnapshots,install_publicInput,SnapshotClients.install_publicInput]

/-- The registered, independently padded snapshot and ordered Memory tables all satisfy
their constraints on the canonical witness produced from this execution. -/
theorem withSnapshots_constraints (free : LookupFree (NativeShard.assembly ctx).tables) (checked : w.Constraints) :
    (withSnapshots ctx run routed data hint packets w).Constraints := by
  let s := ctx.source.sail.memorySnapshot
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  let rows := terminals s stream keys data hint
  have layout := MixedMemoryHistory.addresses_in_layout run routed
  have ordered := terminals_ordered s stream keys layout.canonical data hint
  have valid := terminals_valid s stream keys layout data hint
  let fits (ram : Bool) := terminal_count_fit ram s stream keys layout.canonical data hint
  have final (ram : Bool) : (AccessInventory.publish (.finalizer ram) (finalTable ram rows data (terminals_fit ram s stream keys layout.canonical data hint)) rfl).Constraints :=
    (publishFinal_constraints ram _ rfl).mpr (finalTable_valid ram rows data _ ordered valid).1
  unfold withSnapshots install
  apply EnsembleWitness.ofTables_constraints (lookupFree ctx free)
  intro t used
  rcases List.mem_append.mp used with start | rest
  · exact (gapTables_valid s rows ordered valid data fits _ t start).1
  rcases List.mem_append.mp rest with finish | prior
  · simp only [finalTables,List.mem_cons,List.not_mem_nil,or_false] at finish
    rcases finish with rfl | rfl | rfl
    · exact final false
    · exact final true
    · exact (terminalTable_valid OrderedFinalProvider.channelName (by decide) rows (fun r hr => (valid r hr).key_lt) data).1
  · exact SnapshotClients.install_constraints ctx run routed data hint keys w free checked t (List.mem_of_mem_drop prior)

/-- At each endpoint all three variable-height consumers use the identical distinct-key
count. This includes the target checker at native slots 94 and 95. -/
theorem boundary_heights (ram : Bool) :
    let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
    let keys := registerRequests (!batch.isEmpty)
    let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
    let ts := terminals ctx.source.sail.memorySnapshot stream keys data hint
    let ht := WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length
    let heights := (withSnapshots ctx run routed data hint packets w).heights
    heights[if ram then 1 else 0]? = some ht ∧ heights[if ram then 4 else 3]? = some ht ∧
      heights[WriteMixedFixedResources.position (.check ram)]? = some ht := by
  intro batch keys stream ts ht heights
  let base := SnapshotClients.install ctx run routed data hint keys w
  let openings := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (ts.map Terminal.key).toArray batch
  let fits := fun ram => terminal_count_fit ram ctx.source.sail.memorySnapshot stream keys (MixedMemoryHistory.canonical run routed) data hint
  change (install ctx base ts data fits openings).heights[if ram then 1 else 0]? = _ ∧
    (install ctx base ts data fits openings).heights[if ram then 4 else 3]? = _ ∧
    (install ctx base ts data fits openings).heights[WriteMixedFixedResources.position (.check ram)]? = _
  rw [install_heights]
  have check := SnapshotClients.install_height ctx run routed data hint keys w .check ram
  rw [SnapshotClients.check_height] at check
  change base.heights[WriteMixedFixedResources.position (.check ram)]? = some ht at check
  refine ⟨?_,?_,?_⟩
  · cases ram <;> rfl
  · cases ram <;> rfl
  · rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; cases ram <;> decide),List.getElem?_drop]
    cases ram <;> exact check

end SP1Clean.Export.NativeShard.OrderedGaps
