import SP1Clean.Export.OrderedSnapshotClients
import SP1Clean.Export.OrderedMemoryGapFunding

/-! # The native Memory boundaries and their six fixed snapshot clients

An original WRITE packet requires at most the x12 boundary key in addition to the
original Memory history. The source initializer, published finalizer and final target
checker are compiled with this same key list, while both endpoint membership banks
are counted from their actual physical clients.
-/

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Circuit Air.Flat TraceGen Semantics Soundness Machine FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary
private abbrev F := ZMod SP1Prime

variable (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx))
attribute [local irreducible] NativeShard.assembly assembly

/-- Populate all twelve affected slots from the packet's actual length demand and the
original sorted Memory stream, then fund the gaps used by the compiled quiet openings. -/
noncomputable def withSnapshots : EnsembleWitness (assembly ctx) :=
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  let keys := registerRequests (!batch.isEmpty)
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let ts := terminals ctx.source.sail.memorySnapshot stream keys data hint
  let openings := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (ts.map Terminal.key).toArray batch
  let fits := fun ram => terminal_count_fit ram ctx.source.sail.memorySnapshot stream keys (MixedMemoryHistory.canonical run routed) data hint
  install ctx (SnapshotClients.install ctx run routed data hint keys w) ts data fits openings

theorem withSnapshots_publicInput : (withSnapshots ctx run routed data hint packets w).publicInput = w.publicInput := by
  simp only [withSnapshots,install_publicInput,SnapshotClients.install_publicInput]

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
