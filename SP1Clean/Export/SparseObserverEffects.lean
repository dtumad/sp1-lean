module

public import SP1Clean.Export.SparseOriginalSupervisor
public import SP1Clean.Export.WriteObserverRows
public import SP1Clean.Proofs.Completeness.HintQueueFundedAllocations
import SP1Clean.Proofs.Completeness.WriteSlicePlans
public import SP1Clean.Proofs.Completeness.WriteMetadataTable

/-! # Native observer input and effect blocks on the sparse execution

Fresh immutable-node and word demands come from every actual HINT cut and the closing
store. These counts fill the genuine WRITE entries. The effect consumers, fixed
metadata and alignment providers, outgoing HINT walk and both terminal tables all
retain their original generated arrays.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Machine FormalModel.Shard Export WriteEffects WriteEffects.Witness WriteAllocation

/-- Immutable counts belonging to newly allocated nodes, including reads in the outgoing walk. -/
@[expose] def freshReads (source target : ExecutionSnapshot) (groups : List Retirement) (out : SparseQueue.Cursor) :
    HintQueueReaders.Demand :=
  (queueDemand target groups out).select (fun ptr => source.host.io.hints.length < ptr)

/-- The actual chronological WRITE inputs after applying their immutable queue reader counts. -/
@[expose] def writeEntries (groups : List Retirement) (reads : Readers) : List Entry :=
  (groups.map Retirement.host).filterMap (fun h => h.write.map (·.entry reads))

/-- Build the two outgoing HINT tables from the actual final clock, live head and complete immutable store. -/
@[expose] def outgoingTables? (target : ExecutionSnapshot) (out : SparseQueue.Cursor) (data : ProverData SP1Field) : Option (List (Table SP1Field)) :=
  let hints := target.host.io.hints
  if fits : HostHintSnapshot.fits hints = true then
    some [HostHintSnapshot.tableFor out.store.1 out.store.2 hints fits data,HostHintSnapshot.Seal.tableFor hints (endQueue out) data]
  else none

/-- Generate the four consecutive WRITE effect tables, including all endpoint metadata counts. -/
@[expose] def effectTables? (source target : ExecutionSnapshot) (entries : List Entry) (data : ProverData SP1Field) : Option (List (Table SP1Field)) := do
  let requests := (inputs entries).dispatches.map Dispatch.request
  let octets := entries.flatMap Entry.decoderRows
  let dispatches := (inputs entries).dispatches
  if fit : WitnessGeneration.demandHeight requests.length ≤ UInt64.size ∧ WitnessGeneration.demandHeight octets.length ≤ UInt64.size ∧
      WitnessGeneration.demandHeight dispatches.length ≤ UInt64.size then
    let metadata ← (streamTable source.host target.host).countedPayload? recordChannel (by intros; trivial)
      (streamTable_height_lt_uint64 source.host target.host) (Metadata.records entries) data
    return [requestTable requests data fit.1,octetTable octets data fit.2.1,metadata,dispatchTable dispatches data fit.2.2]
  else none

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow} {groups : List Retirement} {out : SparseQueue.Cursor × AccessFrontier}
    (ending : AtCut image source events events.length out) (len : groups.length = events.length)
    (atRows : ∀ i event, events[i]? = some event → ∃ r, groups[i]? = some r ∧ Retirement.At image source events rows i event r)

include ending len atRows in
/-- Both sides of the incoming allocation frontier use the same chronological HINT demands. -/
theorem freshReads_of_cuts : freshReads source target groups out.1 = HintQueueReaders.freshDemand run := by
  rw [freshReads,queueDemand_of_cuts run ending len atRows]
  rfl

include run len atRows in
/-- The sparse emissions give the genuine chronological WRITE tape at every reader assignment. -/
theorem writeEntries_of_cuts (readers : Readers) : native? image source events readers = some (writeEntries groups readers) :=
  (host_inputs run len atRows readers).2.1

/-- WRITE observation packets are invariant under assignment of their immutable readers. -/
theorem writeEntries_packets (groups : List Retirement) (readers : Readers) :
    (inputs (writeEntries groups readers)).packets = observedPackets groups := by
  simp only [writeEntries,inputs,List.map_filterMap,List.filterMap_map,observedPackets,Function.comp_def]
  apply List.filterMap_congr rfl
  intro r _
  cases eqn : r.host.write <;> rfl

/-- The sparse cursor builds the genuine outgoing reader and the singleton that seals it. -/
theorem outgoingTables?_of_cut {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {out : SparseQueue.Cursor × AccessFrontier} (ending : AtCut ctx.image ctx.source events events.length out) (data : ProverData SP1Field) :
    outgoingTables? ctx.target out.1 data = some (WriteObservationAssembly.outgoingTables (ctx := ctx) run data) := by
  have done := ending.1.stored
  rw [List.take_length,HintQueueReaders.finalCursor_done run] at done
  simp only [outgoingTables?,dite_eq_left (InstalledAssembly.admissible_hint_snapshot_fits run),WriteObservationAssembly.outgoingTables,
    ← Option.some.inj done,endQueue_eq run ending]

/-- The actual published hook queries and physical heights construct exactly the reference effect tables. -/
theorem effectTables?_of_execution (readers : Readers) {entries : List Entry} (collected : native? image source events readers = some entries)
    (cap : EffectFits events entries (.fromEndpoints source.host target.host)) (data : ProverData SP1Field) :
    effectTables? source target entries data =
      some (WriteObservationAssembly.effectMiddle cap data (Metadata.table run readers collected data)) := by
  let t := streamTable (p := SP1Prime) source.host target.host
  have metadata := t.countedPayload?_of_covered recordChannel (by intros; trivial) (streamTable_height_lt_uint64 source.host target.host)
    (Metadata.records entries) (Metadata.available run readers collected) data
  dsimp only [effectTables?]
  rw [dite_eq_left ⟨cap.requests,cap.decoders,cap.dispatches⟩,metadata]
  rfl

end SP1Clean.TraceGen.SparseTape
