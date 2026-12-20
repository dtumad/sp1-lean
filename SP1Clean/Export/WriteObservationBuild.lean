module

public import SP1Clean.Export.WriteObservationSources
import SP1Clean.Proofs.Completeness.WriteCountedRouting
import SP1Clean.Proofs.Completeness.WriteCountedData
import SP1Clean.Proofs.Completeness.WriteBufferAssembly
public import ToClean.Air.AppendedBuild
import ToClean.Air.MessageFilter

/-! # Installing the source, supply and probe rows at their genuine physical positions

The source data comes from the original supervisor's actual tables. Counted routing emits the
requested reads and closes the raw private channels against those exact physical publications.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics WriteProbe AccessInventory Counted WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

attribute [local irreducible] base withSources preprocessing

/-- Assemble the complete observer suffix against the actual original supervisor. All arrays
are canonically rebound to the shared public header and full list of tables. -/
@[expose] def build (original : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map (·.component) = tables source target) :
    EnsembleWitness (preprocessing image source target final) :=
  (appended image source target final).extend (installSources original) suffix registered

theorem build_publicInput (w : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map Table.component = tables source target) :
    (build w suffix registered).publicInput = w.publicInput :=
  ((appended image source target final).extend_publicInput (installSources w) suffix registered).trans
    (installSources_publicInput w)

/-- Decorating the publishers and deriving the shared witness data preserve the original
and appended row arrays in their physical order. -/
theorem build_arrays (original : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map Table.component = tables source target) :
    (build original suffix registered).tables.map Table.table =
      original.tables.map Table.table ++ suffix.map Table.table := by
  rw [build,Ensemble.AppendedTables.extend_arrays,installSources,Ensemble.SameRows.arrays]

/-- Every slot of the original supervisor keeps its row array in the observer witness. -/
theorem build_cells (original : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map Table.component = tables source target) (i : Fin (base image source target final).tables.length) :
    ((build original suffix registered).tables.map Table.table)[i.val]? = (original.tables.map Table.table)[i.val]? := by
  rw [build_arrays,List.getElem?_append_left]
  rw [List.length_map,← original.same_length]
  exact i.isLt

theorem build_heights (original : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map (·.component) = tables source target) :
    (build original suffix registered).heights = original.heights ++ suffix.map (·.length) := by
  change ((appended image source target final).extend _ _ _).heights = _
  rw [Ensemble.AppendedTables.extend_heights]
  exact congrArg (fun hs => hs ++ suffix.map (·.length)) ((sameRows image source target final).symm.heights original)

theorem build_ledger (original : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map (·.component) = tables source target) (ch : RawChannel SP1Field) :
    (build original suffix registered).interactionsWith ch =
      (installSources original).interactionsWith ch ++ suffix.flatMap (·.interactionsWith ch) :=
  (appended image source target final).extend_ledger _ suffix registered ch

/-- Every suffix row uses its local circuit assertions and structural channels. -/
theorem suffix_lookupFree (source target : ExecutionSnapshot) : LookupFree (tables source target) := by
  let rest := (tables source target).drop 7
  change LookupFree (ReadbackSupply.component :: WriteProbe.component :: WritePacket.component ::
    WriteBuffer.spanComponent :: WriteBuffer.wordComponent :: WriteEffects.requestComponent :: WriteEffects.wordComponent :: rest)
  simp only [LookupFree.cons_iff]
  refine ⟨Counted.supply_lookupFree, Counted.probe_lookupFree, ?_, ?_, ?_, ?_, ?_, effect_lookupFree source target⟩
  all_goals apply Component.lookups_eq_nil_of_main; intro input offset
  · exact Guarded.main_lookups WritePacket.circuit WritePacket.guardSupported input offset
  · exact Guarded.main_lookups WriteBuffer.spanCircuit WriteBuffer.spanGuardSupported input offset
  · exact Guarded.main_lookups WriteBuffer.stepCircuit WriteBuffer.stepGuardSupported input offset
  · exact Guarded.main_lookups WriteEffects.requestCircuit WriteEffects.requestGuardSupported input offset
  · exact Guarded.main_lookups WriteEffects.wordCircuit WriteEffects.wordGuardSupported input offset

/-- The entire observer uses assertions and registered channels on its physical tables. -/
theorem preprocessing_lookupFree : LookupFree (preprocessing image source target final).tables := by
  rw [(appended image source target final).tables]
  exact (supervisor_lookupFree image source target final).append (suffix_lookupFree source target)

theorem build_constraints (w : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map (·.component) = tables source target) (prior : w.Constraints)
    (added : ∀ t ∈ suffix, t.Constraints) : (build w suffix registered).Constraints := by
  let placement := appended image source target final
  exact placement.extend_constraints (installSources w) suffix registered preprocessing_lookupFree (installSources_constraints w prior) added

/-- Installation keeps the full original read-back source block, in physical order up to a
permutation of component groups. -/
theorem installed_sources (w : EnsembleWitness (base image source target final)) :
    ((installSources w).interactionsWith readbackChannel.toRaw).Perm (sources.flatMap (fun id =>
      (publish id (raw w id) (raw_registered w id)).interactionsWith readbackChannel.toRaw)) := by
  apply (WriteSourceRegistry.readback_ledger (installSources w)).trans (List.Perm.of_eq ?_)
  apply List.flatMap_congr
  intro id _
  have installed := (publish_project (installSources w) id).trans (installSources_publish w id)
  exact congrArg (fun t : Table SP1Field => t.interactionsWith readbackChannel.toRaw) installed

/-- The canonical read-back protocol, including the supplier row block, is the original
source ledger up to permutation of the two groups. -/
theorem installed_readback_perm (w : EnsembleWitness (base image source target final)) (supply : Table SP1Field) :
    ((installSources w).interactionsWith readbackChannel.toRaw ++ supply.interactionsWith readbackChannel.toRaw).Perm
      (AccessInventory.ledger (raw w) (raw_registered w) supply) := by
  simpa only [AccessInventory.ledger, List.flatMap_cons, List.flatMap_map] using
    (List.perm_append_comm.trans ((installed_sources w).append_left (supply.interactionsWith readbackChannel.toRaw)))

end SP1Clean.Export.WriteObservationAssembly
