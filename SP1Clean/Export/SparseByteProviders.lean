import SP1Clean.Export.WriteFundedByteProviders
import ToClean.Air.ComputedReadCounts

/-! # Executable funding for all 23 native Byte and Range tables

The public verifier and the 75 original clients emit the physical demand, including
zero rows. The normal Clean tally allocates the exact paid buckets. A further native
extension can contribute its evaluated reads before any of these providers is built.
-/

namespace SP1Clean.Export.WriteGeneratedByteClients
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard Channels WriteSourceRegistry
open ByteProviderDemand
private abbrev F := ZMod SP1Prime
private abbrev bus := (byteChannel (p := SP1Prime)).toRaw

/-- Evaluate the actual public program and client-table rows and select the registered Byte channel by name. -/
def collect (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State F)
    (data : ProverData F) (header : SP1PublicIO F) (clients : List (Table F)) : List (Interaction F) :=
  let program := (base image source target finish).verifierOperations
  (program.interactionValues (headerData data header).publicEnvironment).filter (fun i => i.channel.name == bus.name) ++
    clients.flatMap (fun t => t.interactions.filter (fun i => i.channel.name == bus.name))

/-- The registered provider window includes the Byte channel on the original supervisor. -/
theorem byte_registered (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State F) :
    bus ∈ (base image source target finish).channels := by
  have used := List.mem_of_getElem? (WriteByteProviderInstallation.registered image source target finish 0)
  exact (base image source target finish).tables_channels _ used (show bus ∈
    (ByteProviderDemand.component (WriteByteProviderInstallation.provider 0)).circuit.channels from List.mem_cons_self)

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (finish : HostHintQueue.State F) (data : ProverData F) (hint : ProverHint F) (header : SP1PublicIO F)
    (packets : List WriteObservations.Packet)

attribute [local irreducible] base supervisor atIndex ByteProviderDemand.table

/-- Executable demand selection equals the complete typed ledger, with the same ordering and multiplicities. -/
theorem collect_eq : collect image source target finish data header (tables run routed finish data hint header packets) =
    demand run routed finish data hint header packets [] := by
  let ens := base image source target finish
  have byteReg := byte_registered image source target finish
  simp only [collect,demand,List.append_nil]
  refine congrArg₂ List.append (ens.verifier_filter_name bus (headerData data header).publicEnvironment byteReg) ?_
  apply List.flatMap_congr
  intro t member
  rw [tables] at member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  let client := atIndex run routed finish data hint header packets (position i) (outside i)
  exact ens.table_filter_name bus client.table (List.mem_of_getElem? client.component) byteReg

/-- Insert the funded 23-table window between its original generated reader slices. -/
def assemble (clients : List (Table F)) (paid : Fin 23 → Table F) : List (Table F) :=
  clients.take 32 ++ List.ofFn paid ++ clients.drop 32

private theorem restore {α : Type*} (ts : List α) (size : ts.length = 98) :
    let cs := ts.take 32 ++ ts.drop 55
    cs.take 32 ++ (ts.drop 32).take 23 ++ cs.drop 32 = ts := by
  intro cs
  have first : (ts.take 32).length = 32 := by simp [size]
  unfold cs
  rw [List.take_left' first,List.drop_left' first,List.append_assoc]
  have tail := List.take_append_drop 23 (ts.drop 32)
  rw [List.drop_drop] at tail
  rw [tail,List.take_append_drop]

private theorem client_layout : (tables run routed finish data hint header packets).map Table.component =
    (base image source target finish).tables.take 32 ++ (base image source target finish).tables.drop 55 := by
  let ens := base image source target finish
  have size := base_length image source target finish
  apply List.ext_getElem
  · simp [tables,size]
  intro j l r
  let i : Fin 75 := ⟨j,by simpa only [tables,List.length_map,List.length_ofFn] using l⟩
  let client := atIndex run routed finish data hint header packets (position i) (outside i)
  have located := clientAt ens.tables size i
  rw [client.component,List.getElem?_eq_getElem r] at located
  simp only [List.getElem_map,tables,List.getElem_ofFn]
  exact Option.some.inj located.symm

/-- All emitted components have the verifier's exact identities in its original 98 positions. -/
theorem assembled_layout (reads : List (Interaction F)) (serve : ∀ i ∈ reads, i.mult ≠ 0 → ByteServable (messageKey i.msg)) :
    let paid := fun i => ByteProviderDemand.table (requested reads) (readerCount reads) (requested_servable reads serve) data
      (WriteByteProviderInstallation.provider i)
    (assemble (tables run routed finish data hint header packets) paid).map Table.component = (base image source target finish).tables := by
  intro paid
  let ens := base image source target finish
  have size := base_length image source target finish
  have bank : (List.ofFn paid).map Table.component = (ens.tables.drop 32).take 23 := by
    apply List.ext_getElem
    · simp [ens,size]
    intro j l _
    let i : Fin 23 := ⟨j,by simpa only [List.length_map,List.length_ofFn] using l⟩
    have registered := WriteByteProviderInstallation.registered image source target finish i
    rw [List.getElem?_eq_getElem (show 32 + i.val < ens.tables.length by change _ < (base image source target finish).tables.length; rw [size]; omega)] at registered
    simp only [List.getElem_map,List.getElem_ofFn,List.getElem_take,List.getElem_drop]
    unfold paid ByteProviderDemand.table
    exact (Option.some.inj registered).symm
  rw [assemble,List.map_append,List.map_append,List.map_take,List.map_drop,bank,client_layout]
  exact restore _ size

/-- Installing the 23 computed buckets and all 75 clients gives the original canonical witness's actual arrays. -/
theorem assembled_arrays (reads : List (Interaction F))
    (serve : ∀ i ∈ reads, i.mult ≠ 0 → ByteServable (messageKey i.msg)) :
    let paid := fun i => ByteProviderDemand.table (requested reads) (readerCount reads) (requested_servable reads serve) data
      (WriteByteProviderInstallation.provider i)
    let rest := WriteByteProviderInstallation.ofReaders image source target finish data reads serve
    let w := supervisor run routed finish data hint header packets rest
    (assemble (tables run routed finish data hint header packets) paid).map Table.table = w.tables.map Table.table := by
  intro paid rest w
  have size : w.tables.length = 98 := w.same_length.symm.trans (base_length ..)
  have providers : (WriteByteLedger.providers w).map Table.table = (List.ofFn paid).map Table.table := by
    apply List.ext_getElem
    · simp [WriteByteLedger.providers,size]
    intro j bound _
    let i : Fin 23 := ⟨j,by simp only [List.length_map,WriteByteLedger.providers,List.length_take,List.length_drop,size] at bound; omega⟩
    have cells := WriteFundedByteProviders.cells run routed finish data hint header packets reads serve i
    have located : 32 + i.val < w.tables.length := by rw [size]; omega
    change (w.tables.map Table.table)[32 + i.val]? = _ at cells
    rw [List.getElem?_map,List.getElem?_eq_getElem located,Option.map_some] at cells
    simp only [WriteByteLedger.providers,List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_ofFn]
    exact Option.some.inj cells
  have combined := congrArg (List.map Table.table) (restore w.tables size)
  change ((WriteByteLedger.clients w).take 32 ++ WriteByteLedger.providers w ++ (WriteByteLedger.clients w).drop 32).map Table.table = _ at combined
  rw [assemble,List.map_append,List.map_append,List.map_take,List.map_drop]
  rw [List.map_append,List.map_append,List.map_take,List.map_drop] at combined
  rw [← client_arrays run routed finish data hint header packets rest,← providers]
  exact combined

end SP1Clean.Export.WriteGeneratedByteClients
