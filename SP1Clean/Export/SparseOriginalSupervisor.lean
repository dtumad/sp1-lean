module

public import SP1Clean.Export.SparseOriginalClients
public import SP1Clean.Export.SparseByteProviders
public import SP1Clean.Export.WriteEndpointJoins
import ToClean.Air.EnsembleCells
import SP1Clean.FormalModel.ShardHeader

/-! # The executable original 98-table mixed supervisor

The finite event tape supplies the private outgoing queue timestamp, every instruction
and host input and every provider count. Each published array belongs to one and the same
canonical original witness. Its complete row constraint system and signed Byte ledger
hold at the public header determined by the two endpoints and commitment statement.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export
open WriteSourceRegistry WriteGeneratedByteClients ByteProviderDemand

/-- Physical rows of the original supervisor together with its actual outgoing queue cursor. -/
structure OriginalRows where
  /-- Encoded last queue clock, head and immutable allocation frontier at the outgoing cut. -/
  finish : HostHintQueue.State SP1Field
  /-- Original 98 tables in verifier order, before canonical replacement of private prover data. -/
  tables : List (Table SP1Field)

/-- Encode exactly the private state retained at the end of the sparse pass. -/
@[expose] def endQueue (out : SparseQueue.Cursor) : HostHintQueue.State SP1Field :=
  HostHintQueue.State.encode out.queueClock out.store.2 out.store.1.size

/-- Fund an already generated source family after every native extension has contributed
its Byte sites. The caller can reuse exactly this family to generate readback observers. -/
@[expose] def fundFamily? (ctx : InstalledAssembly.Context) (finish : HostHintQueue.State SP1Field) (family : Origin → Table SP1Field)
    (extra : List (Interaction SP1Field)) (data : ProverData SP1Field) : Option OriginalRows := do
  let clients := ordered ctx.image ctx.source ctx.target finish family
  let demand := collect ctx.image ctx.source ctx.target finish data ctx.header clients ++ extra
  let paid ← WriteByteProviderInstallation.tables? demand data
  return ⟨finish,assemble clients paid⟩

/-- Compile the tables on an actual finite pass. Extension reads participate in the original
23 buckets when additional observed components are installed. -/
@[expose] def fundOriginal? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (groups : List Retirement)
    (out : SparseQueue.Cursor) (extra : List (Interaction SP1Field)) (data : ProverData SP1Field) (hint : ProverHint SP1Field) : Option OriginalRows := do
  let family ← clientFamily? ctx.image ctx.source ctx.target events groups out data hint
  fundFamily? ctx (endQueue out) family extra data

/-- Compile the whole original supervisor from only the public context and the event tape. -/
@[expose] def original? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) : Option OriginalRows :=
  match retirements? ctx.image ctx.source events with
  | none => none
  | some (groups,out) => fundOriginal? ctx events groups out.1 [] (.empty SP1Field) (.empty SP1Field)

/-- The finite outgoing cursor seals exactly the last queue access of the released execution. -/
theorem endQueue_eq {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {out : SparseQueue.Cursor × AccessFrontier} (cut : AtCut ctx.image ctx.source events events.length out) :
    endQueue out.1 = WriteObservationAssembly.outgoingState (ctx := ctx) run := by
  have stored := cut.1.stored
  rw [List.take_length,HintQueueReaders.finalCursor_done run] at stored
  have clock := cut.1.queue
  rw [List.take_length] at clock
  simp only [endQueue,WriteObservationAssembly.outgoingState,clock,← Option.some.inj stored]

attribute [local irreducible] base supervisor reference collect demand WriteGeneratedByteClients.tables endQueue assemble
  WriteByteProviderInstallation.tables? WriteByteProviderInstallation.ofReaders

/-- Every released statement execution inside the native limits compiles. All 98 output arrays
belong to one original witness with its genuine private queue clock, public header, all row
constraints and signed Byte funding on every field message. -/
theorem original?_of_statement {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) :
    let run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events := execution.1.1.mono bounds
    ∃ made, original? ctx events = some made ∧ made.finish = WriteObservationAssembly.outgoingState (ctx := ctx) run ∧
      made.tables.map Table.component = (base ctx.image ctx.source ctx.target made.finish).tables ∧
      ∃ w : EnsembleWitness (base ctx.image ctx.source ctx.target made.finish),
        w.publicInput = ctx.header ∧ made.tables.map Table.table = w.tables.map Table.table ∧
        w.Constraints ∧ LogUpBalanced (w.interactionsWith Channels.byteChannel.toRaw) := by
  intro run
  let release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events := ⟨run,execution.1.2⟩
  obtain ⟨rows,routed,count⟩ := admissibleExecution_routeMixedRows run
  obtain ⟨groups,out,pass,ending,len,entries⟩ := retirements?_of_admissible run routed
  let finish := endQueue out.1
  let packets := observedPackets groups
  let data := ProverData.empty SP1Field
  let hint := ProverHint.empty SP1Field
  let clients := tables release routed finish data hint ctx.header packets
  let input := demand release routed finish data hint ctx.header packets []
  have limbs : ctx.header.LimbBounds := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  have typed := reads release routed finish data hint ctx.header packets limbs [] (fun _ h => by cases h)
  let serve := fun i (mem : i ∈ input) => (typed i mem).2
  let paid := fun i => ByteProviderDemand.table (requested input) (readerCount input) (requested_servable input serve) data
    (WriteByteProviderInstallation.provider i)
  let bank := WriteByteProviderInstallation.ofReaders ctx.image ctx.source ctx.target finish data input serve
  let w := supervisor release routed finish data hint ctx.header packets bank
  let made : OriginalRows := ⟨finish,assemble clients paid⟩
  have hdr : w.publicInput = ctx.header := by unfold w supervisor; rfl
  refine ⟨made,?_,endQueue_eq run ending,assembled_layout release routed finish data hint ctx.header packets input serve,
    w,hdr,assembled_arrays release routed finish data hint ctx.header packets input serve,
    WriteFundedByteProviders.original_constraints release routed finish data hint ctx.header packets input serve,
    (WriteFundedByteProviders.original release routed finish data hint ctx.header packets limbs).1⟩
  have families := clientFamily?_of_cuts release routed data hint ending len count entries
  have selected := tables_eq_ordered release routed finish data hint ctx.header packets
  have counted := collect_eq release routed finish data hint ctx.header packets
  change collect ctx.image ctx.source ctx.target finish data ctx.header clients = input at counted
  change clients = ordered ctx.image ctx.source ctx.target finish (reference release routed data hint packets) at selected
  rw [original?,pass]
  change fundOriginal? ctx events groups out.1 [] data hint = some made
  unfold fundOriginal?
  rw [families]
  dsimp only [Bind.bind,Option.bind_some,fundFamily?]
  dsimp only [clients,finish,packets] at selected
  rw [← selected]
  change (WriteByteProviderInstallation.tables?
      (collect ctx.image ctx.source ctx.target finish data ctx.header clients ++ []) data).bind _ = some made
  rw [List.append_nil,counted,WriteByteProviderInstallation.tables?_of_readers input data serve]
  rfl

end SP1Clean.TraceGen.SparseTape
