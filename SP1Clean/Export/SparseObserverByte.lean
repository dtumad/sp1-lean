module

public import SP1Clean.Export.SparseObserverEffects
import SP1Clean.Export.WriteObserverByteReaders

/-! # Funding the original Byte providers from the installed observer's physical occurrences

Evaluation selects the verifier's public sites, all 75 original nonproviders and all 19
observer components. The same native tally builds the original provider window and pays
the complete Byte ledger after the readback decorations and suffix installation.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export WriteSourceRegistry
open WriteGeneratedByteClients ByteProviderDemand

/-- Select all real and disabled Byte sites of the physical observer tables in order. -/
@[expose] def observerByteRows (suffix : List (Table SP1Field)) : List (Interaction SP1Field) :=
  suffix.flatMap fun t => t.interactions.filter (fun i => i.channel.name == (Channels.byteChannel (p := SP1Prime)).toRaw.name)

/-- Name selection coincides with typed channel selection for all nineteen registered tables. -/
theorem observerByteRows_eq {source target : ExecutionSnapshot} (image : ProgramImage) (finish : HostHintQueue.State SP1Field)
    {suffix : List (Table SP1Field)} (registered : suffix.map Table.component = WriteObservationAssembly.tables source target) :
    observerByteRows suffix = suffix.flatMap (·.interactionsWith Channels.byteChannel.toRaw) := by
  let ens := WriteObservationAssembly.preprocessing image source target finish
  have listed {c : Component SP1Field} (member : c ∈ WriteObservationAssembly.tables source target) : c ∈ ens.tables := by
    rw [show ens.tables = _ from (WriteObservationAssembly.appended image source target finish).tables]
    exact List.mem_append_right _ member
  have span : WriteBuffer.spanComponent ∈ WriteObservationAssembly.tables source target :=
    List.getElem_mem (l := WriteObservationAssembly.tables source target) (n := 3) (by change 3 < 19; decide)
  have bus : Channels.byteChannel.toRaw ∈ ens.channels := ens.tables_channels _ (listed span)
    (show Channels.byteChannel.toRaw ∈ WriteBuffer.spanComponent.circuit.channels from List.mem_cons_self)
  apply List.flatMap_congr
  intro t mem
  exact ens.table_filter_name Channels.byteChannel.toRaw t (listed (registered ▸ List.mem_map_of_mem (f := Table.component) mem)) bus

attribute [local irreducible] base WriteGeneratedByteClients.supervisor WriteGeneratedByteClients.tables
  WriteGeneratedByteClients.reference WriteGeneratedByteClients.collect WriteGeneratedByteClients.assemble

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (finish : HostHintQueue.State SP1Field) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {suffix : List (Table SP1Field)} (registered : suffix.map Table.component = WriteObservationAssembly.tables ctx.source ctx.target)
    (bounded : ctx.header.LimbBounds)
    (observed : WriteByteConsumers.Reads (suffix.flatMap (·.interactionsWith Channels.byteChannel.toRaw)))

include registered in
/-- Once the observer rows are emitted, the executable provider window and every original cell
belong to exactly the canonical supervisor funded by the whole native reader ledger. -/
theorem fundFamily?_observer :
    let pulls := demand run routed finish data hint ctx.header packets suffix
    let typed := reads run routed finish data hint ctx.header packets bounded suffix observed
    let paid := fun i => ByteProviderDemand.table (requested pulls) (readerCount pulls)
      (requested_servable pulls (fun i mem => (typed i mem).2)) data (WriteByteProviderInstallation.provider i)
    let clients := WriteGeneratedByteClients.tables run routed finish data hint ctx.header packets
    fundFamily? ctx finish (reference run routed data hint packets) (observerByteRows suffix) data = some ⟨finish,assemble clients paid⟩ := by
  intro pulls typed paid clients
  have same : collect ctx.image ctx.source ctx.target finish data ctx.header clients ++ observerByteRows suffix = pulls := by
    rw [observerByteRows_eq ctx.image finish registered,collect_eq run routed finish data hint ctx.header packets]
    simp only [pulls,demand,List.append_nil,List.flatMap_append,List.append_assoc]
  have assigned := WriteByteProviderInstallation.tables?_of_readers pulls data (fun i mem => (typed i mem).2)
  have order := tables_eq_ordered run routed finish data hint ctx.header packets
  dsimp only [fundFamily?]
  rw [← order,same,assigned]
  rfl

end SP1Clean.TraceGen.SparseTape
