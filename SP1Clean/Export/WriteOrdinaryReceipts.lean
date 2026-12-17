module

public import SP1Clean.Export.WriteOrdinaryObservationLedger
import SP1Clean.Proofs.Completeness.OrdinaryReceiptBuckets
import ToClean.Air.TableEvaluation

/-! # Matching instruction receipts to the mixed tape's observation consumer

Every padded row in the twenty-five installed instruction buckets costs one receipt.
The active subset is the stable partition of the very same mixed tape that supplies
the consumer. Repeated successors retain their multiplicity under that partition.
-/

public section

namespace SP1Clean.Export.WriteOrdinaryReceipts
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry WriteMixedSourceTables
private abbrev push (r : RoutedEvent) := InstructionReceipt.channel.pushedValue r.rawPushState.toMessage

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
    {events : List ExecutionEvent} (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (bank : WriteMixedControlTables.Remaining image source target finish)

attribute [local irreducible] HostObserved.ensemble WriteMixedSourceTables.ofExecution originalSlot

/-- Replacing the shared prover data preserves the ledger of each generated instruction
bucket, in the original supervisor's physical order. -/
theorem instruction_block (bus : RawChannel SP1Field) :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    ((w.tables.drop 7).take 25).flatMap (·.interactionsWith bus) =
      InstructionChipId.all.flatMap (fun id => (compiledSource run routed data hint packets (.ordinary id)).interactionsWith bus) := by
  intro w
  let src (id : InstructionChipId) := compiledSource run routed data hint packets (.ordinary id)
  have eqSource (id : InstructionChipId) : (raw w (.ordinary id)).interactionsWith bus = (src id).interactionsWith bus :=
    Table.interactionsWith_eq_of_rows _ _ _ (compiledSource_rows run routed data hint packets finish header (WriteMixedHostTables.install run.1 data (WriteMixedFixedResources.install run routed data hint packets
        (WriteMixedControlTables.install run routed data bank))) (.ordinary id))
      (congrArg (fun c : Component SP1Field => c.operations.interactionsWith bus) ((raw_registered w _).trans
        (compiledSource_registered run routed data hint packets _).symm))
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp only [List.length_map,List.length_take,List.length_drop,w.same_length.symm.trans (base_length ..),
      InstructionChipId.all_length]
    decide
  · intro n hl hr
    have bound : n < 25 := by simpa only [List.length_map,InstructionChipId.all_length] using hr
    let id := InstructionChipId.all[n]'bound
    have idx : InstructionChipId.all.idxOf id = n := InstructionChipId.all_nodup.getElem_inj_iff.mp
      (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (InstructionChipId.mem_all id)))
    have located : (originalSlot image source target finish (.ordinary id)).index.val = 7+n :=
      (originalSlot_index ..).trans (congrArg (7 + ·) idx)
    simp only [List.getElem_map,List.getElem_take,List.getElem_drop]
    apply Eq.trans _ (eqSource id)
    apply congrArg (fun t : Table SP1Field => t.interactionsWith bus)
    exact getElem_congr_idx located.symm

/-- Cost of the independently rounded ordinary buckets and their chronological consumer. -/
@[expose] def sites (rows : List RoutedEvent) : Nat :=
  (InstructionChipId.all.map (EventBuckets.paddedHeight rows)).sum + WitnessGeneration.demandHeight rows.length

/-- Every instruction and consumer row on the constructed supervisor is counted and
the complete signed receipt ledger balances for every message. -/
theorem compiled :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    CheckedLedger (w.interactionsWith InstructionReceipt.channel.toRaw) (sites (rows.filterMap MixedCompiledRow.ordinaryObservation?)) := by
  intro w
  let es := rows.filterMap MixedCompiledRow.ordinaryObservation?
  let src (id : InstructionChipId) := compiledSource run routed data hint packets (.ordinary id)
  let producers := InstructionChipId.all.flatMap (fun id => (src id).interactionsWith InstructionReceipt.channel.toRaw)
  obtain ⟨rs,ordered,count,_,fit,_,_,_,_,_,paid,_⟩ := admissibleExecution_observationWitness run.1 data
  have emitted : routeObservations? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some es := by
    rw [routeObservations?,routed]; rfl
  obtain rfl := Option.some.inj (emitted.symm.trans ordered)
  obtain ⟨rs,again,_,ready⟩ := releaseAdmissibleExecution_instructionBuckets run
  obtain rfl := Option.some.inj (emitted.symm.trans again)
  have per (id : InstructionChipId) : ((src id).interactionsWith InstructionReceipt.channel.toRaw).filter (fun i => decide (i.mult ≠ 0)) =
      (EventBuckets.ofChronological es id).map (fun e => push ⟨id,e⟩) :=
    InstalledInstructionTables.active_receipts id _ data hint ((heights run routed).ordinary id) (ready id).2
  have active : ((producers.filter (fun i => decide (i.mult ≠ 0)))).Perm (es.map push) := by
    dsimp only [producers]
    rw [List.filter_flatMap]
    simp only [per]
    simpa only [EventBuckets.physical,List.map_flatMap,List.map_map,Function.comp_def] using (EventBuckets.physical_perm es).map push
  have producerSize : producers.length = (InstructionChipId.all.map (EventBuckets.paddedHeight es)).sum := by
    rw [List.length_flatMap]
    apply congrArg List.sum
    exact List.map_congr_left fun id _ => InstalledInstructionTables.table_receipt_count id _ data hint ((heights run routed).ordinary id)
  let consumer := SP1Clean.OrdinaryObservation.paddedTable source.sail es (WitnessGeneration.demandPadding es.length) data fit
  have observation := WriteMixedHostTables.observation_block_ledger run routed data hint header packets bank InstructionReceipt.channel.toRaw
  have block := congrArg (List.flatMap (fun t : Table SP1Field => t.interactionsWith InstructionReceipt.channel.toRaw)) (WriteMixedHostTables.observation_tables run.1 data emitted fit)
  simp only [List.flatMap_map,List.flatMap_cons] at block
  replace observation := observation.trans block
  have terminals (selected : SP1Clean.OrdinaryObservation.Mode) (input) :
      (observationTerminalTables selected input data).flatMap (·.interactionsWith InstructionReceipt.channel.toRaw) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t mem
    obtain ⟨mode,_,rfl⟩ := List.mem_map.mp mem
    apply Table.interactionsWith_nil_of_channel_not_mem
    change InstructionReceipt.channel.toRaw ∉ (Soundness.OrdinaryObservation.terminalComponent (p := SP1Prime) mode).circuit.channels
    rw [OrdinaryObservation.terminal_channels]
    have distinct : InstructionReceipt.channel.toRaw ≠ SP1Clean.OrdinaryObservation.stateChannel.toRaw := ne_of_apply_ne RawChannel.name (by decide)
    simp [distinct]
  rw [terminals,List.append_nil] at observation
  have ledger : w.interactionsWith InstructionReceipt.channel.toRaw = producers ++ consumer.interactionsWith InstructionReceipt.channel.toRaw := by
    rw [show w.interactionsWith InstructionReceipt.channel.toRaw = _ from HostObserved.receipt_interactions w,observation,
      instruction_block run routed data hint header packets bank InstructionReceipt.channel.toRaw]
  rw [ledger]
  apply CheckedLedger.of_size_lt
  · exact (List.length_append ..).trans (congrArg₂ (· + ·) producerSize (observation_counts source.sail target.sail es data fit).2.2.1)
  · have first := EventBuckets.sum_padded_heights es
    have second := (WitnessGeneration.demandHeight_bounds es.length).2
    have limited := (List.countP_le_length (l := events) (p := ExecutionEvent.isOrdinary)).trans run.1.work.1
    change _ ≤ 2 ^ 21 at limited
    change (InstructionChipId.all.map (EventBuckets.paddedHeight es)).sum + WitnessGeneration.demandHeight es.length < SP1Prime
    apply lt_trans ?_ pow25_lt_sp1Prime
    omega
  · intro msg
    have same := (balanceOf_filter_nonzero producers msg).symm.trans (balanceOf_perm active)
    rw [balanceOf_append,same,← balanceOf_append]
    exact paid msg

end SP1Clean.Export.WriteOrdinaryReceipts
