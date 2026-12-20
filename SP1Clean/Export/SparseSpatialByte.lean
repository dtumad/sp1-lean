module

public import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialObserverByteRegistry
import ToClean.Air.ComputedReadCounts
import ToClean.Air.EnsembleCells

/-! # Funding the spatial verifier's Byte window from physical tables

The verifier and all clients outside the 23 provider slots supply the evaluated occurrences.
A successful native tally installs its provider rows at those exact slots. For the certified
spatial clients this computation returns the canonical funded witness.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.ByteFunding
open Circuit Air.Flat Semantics Soundness ByteProviderDemand

variable (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))

/-- All real and disabled Byte interactions of the public verifier and its spatial clients. -/
@[expose] def physicalReaders : List (Interaction SP1Field) :=
  let ens := withCumulativeResources ctx
  (ens.verifierOperations.interactionValues w.data.publicEnvironment).filter (fun i => i.channel.name == (Channels.byteChannel (p := SP1Prime)).toRaw.name) ++
    (w.tables.take 32 ++ w.tables.drop 55).flatMap (fun t => t.interactions.filter (fun i => i.channel.name == (Channels.byteChannel (p := SP1Prime)).toRaw.name))

/-- Selecting the registered channel by name retains its complete typed ledger. -/
theorem physicalReaders_eq : physicalReaders ctx w = readers ctx w := by
  let ens := withCumulativeResources ctx
  have bus : Channels.byteChannel.toRaw ∈ ens.channels :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (spatial_byte_registered ctx)))
  refine congrArg₂ List.append (ens.verifier_filter_name Channels.byteChannel.toRaw _ bus) (List.flatMap_congr fun t member => ?_)
  have original : t ∈ w.tables := (List.mem_append.mp member).elim List.mem_of_mem_take List.mem_of_mem_drop
  exact ens.table_filter_name Channels.byteChannel.toRaw t (w.tables_map_component ▸ List.mem_map_of_mem (f := Table.component) original) bus

/-- Rebuild the exact 23 provider buckets and bind every retained table to the final data.
Construction takes the physical witness and the public context. -/
@[expose] def replace? : Option (EnsembleWitness (withCumulativeResources ctx)) :=
  match built : WriteByteProviderInstallation.tables? (physicalReaders ctx w) w.data with
  | none => none
  | some paid => some (installBank ctx w (List.ofFn paid) (WriteByteProviderInstallation.tables?_components built))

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
    · rw [installBank, EnsembleWitness.ofTables_publicInput, header]
    · rw [installBank, arrays, EnsembleWitness.ofTables_tables, withDerivedData_map_table,
        WriteByteProviderInstallation.ofFn_provider tables]
      rfl

end SP1Clean.Export.NativeShard.SpatialReads.ByteFunding
