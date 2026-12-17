module

public import SP1Clean.Export.WriteGeneratedByteClients
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Proofs.Completeness.ObservationCapacity
import SP1Clean.Export.WriteMixedHostData
import ToClean.Air.TableEvaluation

/-! # The ordinary observation ledger on the mixed supervisor

The chronological consumer spans the ordinary subsequence of the mixed tape. Its
two edges per padded row and the single selected terminal connect the verifier's
actual source and target. All four physical tables retain their original cells.
-/

public section

namespace SP1Clean.Export.WriteMixedHostTables
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry
open SP1Clean.OrdinaryObservation (startFor finalFor stateChannel)

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
    {events : List ExecutionEvent} (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (rest : WriteMixedControlTables.Remaining image source target finish)

attribute [local irreducible] HostObserved.ensemble HostObserved.observationSlot WriteMixedSourceTables.ofExecution table

/-- Every channel on the four original observation tables has the exact ledger of
the generated rows, including padding and the unselected terminal tables. -/
theorem observation_block_ledger (ch : RawChannel SP1Field) :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets rest
    ((w.tables.drop 90).take 4).flatMap (·.interactionsWith ch) =
      (List.finRange 4).flatMap (fun i => (table run.1 data (.observation i)).interactionsWith ch) := by
  intro w
  rw [HostObserved.observation_block w]
  change ((List.finRange 4).map (HostObserved.observationTable w)).flatMap _ = _
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  let slot := HostObserved.observationSlot (p := SP1Prime) (image := image) (source := source) (target := target) (final := finish) i
  have generated : (w.tables.map Table.table)[position (.observation i)]? = some (table run.1 data (.observation i)).table :=
    original_arrays run routed data hint header (WriteMixedFixedResources.install run routed data hint packets
      (WriteMixedControlTables.install run routed data rest)) packets (.observation i)
  have located : slot.index.val = position (.observation i) := HostObserved.observationSlot_position (image := image) (source := source) (target := target) (final := finish) i
  rw [← located,List.getElem?_map,List.getElem?_eq_getElem (by rw [← w.same_length]; exact slot.index.isLt)] at generated
  apply Table.interactionsWith_eq_of_rows (slot.table w) (table run.1 data (.observation i)) ch (Option.some.inj generated)
  exact congrArg (fun c : Component SP1Field => c.operations.interactionsWith ch)
    ((slot.table_component w).trans (registered run.1 data (.observation i)).symm)

/-- The complete installed observation-state ledger balances at the physical height
determined by the ordinary events, even on empty and host-only segments. -/
theorem compiled_observation_state :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets rest
    CheckedLedger (w.interactionsWith stateChannel.toRaw) (2 * WitnessGeneration.demandHeight (events.countP ExecutionEvent.isOrdinary) + 4) := by
  intro w
  obtain ⟨rs,emitted,count,_,fit,_,_,_,_,_,_,signed⟩ := admissibleExecution_observationWitness run.1 data
  have sizes := (observation_counts source.sail target.sail rs data fit).2.2.2
  have size := sizes.trans (congrArg (fun n => 2 * WitnessGeneration.demandHeight n + 4) count)
  have bound := (admissibleExecution_observationFits run.1).2
  change _ ≤ SP1Prime - 1 at bound
  have physical := observation_block_ledger run routed data hint header packets rest stateChannel.toRaw
  have block := congrArg (List.flatMap (fun t : Table SP1Field => t.interactionsWith stateChannel.toRaw)) (observation_tables run.1 data emitted fit)
  simp only [List.flatMap_map,List.flatMap_cons] at block
  rw [show w.interactionsWith stateChannel.toRaw = _ from HostObserved.state_interactions w,physical.trans block,← List.append_assoc]
  exact CheckedLedger.of_size_lt size (bound.trans_lt (by decide)) signed

end SP1Clean.Export.WriteMixedHostTables
