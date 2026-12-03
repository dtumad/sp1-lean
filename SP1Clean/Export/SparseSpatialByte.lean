import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialObserverByteRegistry
import ToClean.Air.ComputedReadCounts
import ToClean.Air.EnsembleCells

/-! # Funding the spatial verifier's Byte window from physical tables

The verifier and all clients outside the 23 provider slots supply the evaluated occurrences.
A successful native tally installs its provider rows at those exact slots. For the certified
spatial clients this computation returns the canonical funded witness.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.ByteFunding
open Circuit Air.Flat Semantics Soundness ByteProviderDemand
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw

variable (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))

/-- All real and disabled Byte interactions of the public verifier and its spatial clients. -/
def physicalReaders : List (Interaction F) :=
  let ens := withCumulativeResources ctx
  (ens.verifierOperations.interactionValues w.data.publicEnvironment).filter (fun i => i.channel.name == byte.name) ++
    (w.tables.take 32 ++ w.tables.drop 55).flatMap (fun t => t.interactions.filter (fun i => i.channel.name == byte.name))

/-- Selecting the registered channel by name retains its complete typed ledger. -/
theorem physicalReaders_eq : physicalReaders ctx w = readers ctx w := by
  let ens := withCumulativeResources ctx
  have bus : byte ∈ ens.channels :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (spatial_byte_registered ctx)))
  refine congrArg₂ List.append (ens.verifier_filter_name byte _ bus) (List.flatMap_congr fun t member => ?_)
  have original : t ∈ w.tables := (List.mem_append.mp member).elim List.mem_of_mem_take List.mem_of_mem_drop
  exact ens.table_filter_name byte t (w.tables_map_component ▸ List.mem_map_of_mem (f := Table.component) original) bus

private theorem ofFn_provider {α : Type*} (f : ByteProviderDemand.Id → α) :
    List.ofFn (fun i : Fin 23 => f (WriteByteProviderInstallation.provider i)) = ByteProviderDemand.all.map f :=
  List.ofFn_getElem_eq_map ByteProviderDemand.all f

private theorem provider_roles {rs : List (Interaction F)} {data : ProverData F} {paid : Fin 23 → Table F}
    (made : WriteByteProviderInstallation.tables? rs data = some paid) :
    (List.ofFn paid).map Table.component = (sp1ProviderTables (p := SP1Prime)).take 23 := by
  dsimp only [WriteByteProviderInstallation.tables?] at made
  split at made
  · cases made
    rw [List.map_ofFn]
    exact ofFn_provider (ByteProviderDemand.component (p := SP1Prime))
  · contradiction

private theorem replace_layout (bank : List (Table F))
    (roles : bank.map Table.component = (sp1ProviderTables (p := SP1Prime)).take 23) :
    (w.tables.take 32 ++ (bank ++ w.tables.drop 55)).map Table.component = (withCumulativeResources ctx).tables := by
  rw [List.map_append,List.map_append,List.map_take,List.map_drop,w.tables_map_component,roles,← registry_window ctx]
  let ts := (withCumulativeResources ctx).tables
  have rest := List.take_append_drop 23 (ts.drop 32)
  rw [List.drop_drop] at rest
  change ts.take 32 ++ ((ts.drop 32).take 23 ++ ts.drop 55) = ts
  rw [show 55 = 32 + 23 by decide,rest,List.take_append_drop]

/-- Rebuild the exact 23 provider buckets and bind every retained table to the final data.
Construction takes the physical witness and the public context. -/
def replace? : Option (EnsembleWitness (withCumulativeResources ctx)) :=
  match built : WriteByteProviderInstallation.tables? (physicalReaders ctx w) w.data with
  | none => none
  | some paid =>
    let bank := List.ofFn paid
    some (EnsembleWitness.ofTables _ (w.tables.take 32 ++ (bank ++ w.tables.drop 55)) w.publicInput
      (replace_layout ctx w bank (provider_roles built)))

attribute [local irreducible] withCumulativeResources replace WriteByteProviderInstallation.tables? ByteProviderDemand.table

/-- On the spatial compiler's certified read ledger, the executable Byte funding returns
the published canonical witness with its original header and all provider multiplicities. -/
theorem replace?_of_readers (typed : WriteByteConsumers.Reads (readers ctx w)) :
    replace? ctx w = some (replace ctx w typed) := by
  let rs := readers ctx w
  let serve := fun i (h : i ∈ rs) => (typed i h).2
  let tables := fun id => ByteProviderDemand.table (requested rs) (readerCount rs) (requested_servable rs serve) w.data id
  have built : WriteByteProviderInstallation.tables? (physicalReaders ctx w) w.data =
      some (fun i => tables (WriteByteProviderInstallation.provider i)) := by
    rw [physicalReaders_eq]
    exact WriteByteProviderInstallation.tables?_of_readers rs w.data serve
  unfold replace?
  split
  · rename_i missing
    rw [built] at missing
    contradiction
  · rename_i paid hit
    cases Option.some.inj (built.symm.trans hit)
    apply congrArg some
    apply EnsembleWitness.eq_of_cells
    · rw [EnsembleWitness.ofTables_publicInput, header]
    · rw [arrays,EnsembleWitness.ofTables_tables,withDerivedData_map_table,ofFn_provider tables]
      rfl

end SP1Clean.Export.NativeShard.SpatialReads.ByteFunding
