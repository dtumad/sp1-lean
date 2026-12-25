module

public import SP1Clean.Export.SpatialHostCallGeometry
public import SP1Clean.Proofs.Completeness.MixedHandlerReceipts

/-! # The entire funded HostCall protocol of the spatial resource shard

The physical ECALL producer and all eight host calls use the same genuine mixed
execution. Their exact site count follows the independent demand heights of the
instruction, control, queue, sixteen commitment lanes and rebuilt WRITE packet.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly WitnessGeneration
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

/-- The newly installed packet is generated from the execution's original authenticated headers. -/
@[expose] def Block.FromPackets (b : Block) (events : List ExecutionEvent) (packets : List WriteObservations.Packet) (data : ProverData SP1Field) : Prop :=
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  ∃ fit, b.packet = WritePacket.table (batch.map (fun r => WritePacket.fromHeader r.span.header)) data fit

/-- Complete count of all physical HostCall occurrences at their actual independent heights. -/
@[expose] noncomputable def hostCallSites
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (data : ProverData SP1Field) (packets : List WriteObservations.Packet) : Nat :=
  demandHeight (events.filterMap MixedSyscallTable.eventCall?).length +
    ((HintHandlers.readTable run data).length + (HintHandlers.lengthTable run false data).length +
      (HintHandlers.lengthTable run true data).length) +
    (ControlHandlers.haltTable run data).length + (ControlHandlers.noopTable run data).length +
    CommitBanks.declarationSites (WriteMixedHostTables.bankRows run false) +
    CommitBanks.declarationSites (WriteMixedHostTables.bankRows run true) + demandHeight packets.length

variable (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field)

private noncomputable abbrev bank (d : Bool) := CommitBanks.callLedger d (WriteMixedHostTables.bankRows run.1 d) data (WriteMixedHostTables.bankLaneFits run.1 d)

private theorem bank_spent (d : Bool) (msg : Array SP1Field) :
    balanceOf (bank (ctx := ctx) run data d) msg =
      balanceOf (((CommitBanks.calls d events).map eventHostMessage).map HostCallChip.channel.pulledValue) msg := by
  have spent := (CommitBanks.callLedger_receipts d (WriteMixedHostTables.bankRows run.1 d) data (WriteMixedHostTables.bankLaneFits run.1 d)).2 msg
  obtain ⟨rs,built,_,handoff,_⟩ := CommitBanks.of_execution run.1 d
  obtain rfl := Option.some.inj ((WriteMixedHostTables.bankRows_eq run.1 d).symm.trans built)
  have messages : (CommitBanks.calls d events).map CommitBanks.message = (CommitBanks.calls d events).map eventHostMessage :=
    List.map_congr_left fun c _ => syscallInstruction_eventMessage AccessFrontier.initial c
  exact spent.trans (congrArg (fun xs => balanceOf (xs.map HostCallChip.channel.pulledValue) msg) (handoff.trans messages))

private noncomputable def halt := (ControlHandlers.haltTable run.1 data).interactionsWith HostCallChip.channel.toRaw
private noncomputable def noop := (ControlHandlers.noopTable run.1 data).interactionsWith HostCallChip.channel.toRaw

private theorem receiver_groups :
    (MixedHostCallTables.handlers.flatMap (fun h => (MixedHostCallTables.table run routed data h).interactionsWith HostCallChip.channel.toRaw)).Perm
      (HintHandlers.callLedger run.1 data ++ halt (ctx := ctx) run data ++ noop (ctx := ctx) run data ++
        bank (ctx := ctx) run data false ++ bank (ctx := ctx) run data true) := by
  let read := (HintHandlers.readTable run.1 data).interactionsWith HostCallChip.channel.toRaw
  let lengths := (HintHandlers.lengthTable run.1 false data).interactionsWith HostCallChip.channel.toRaw ++
    (HintHandlers.lengthTable run.1 true data).interactionsWith HostCallChip.channel.toRaw
  let other := halt (ctx := ctx) run data ++ noop (ctx := ctx) run data ++
    bank (ctx := ctx) run data false ++ bank (ctx := ctx) run data true
  have inRegistry : MixedHostCallTables.handlers.flatMap (fun h => (MixedHostCallTables.table run routed data h).interactionsWith HostCallChip.channel.toRaw) =
      read ++ (other ++ lengths) := by
    simp only [MixedHostCallTables.handlers,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.flatMap_map,
      other,lengths,bank,CommitBanks.callLedger,List.append_nil,List.append_assoc,
      MixedHostCallTables.table,WriteMixedHostTables.bank_lane]
    rfl
  rw [inRegistry]
  simpa only [read,lengths,other,HintHandlers.callLedger,List.append_assoc] using (show (other ++ lengths).Perm (lengths ++ other) from List.perm_append_comm).append_left read

private theorem ctrl_spent (msg : Array SP1Field) :
    balanceOf (halt (ctx := ctx) run data) msg = balanceOf (((ControlHandlers.calls .halt events).map eventHostMessage).map HostCallChip.channel.pulledValue) msg ∧
    balanceOf (noop (ctx := ctx) run data) msg = balanceOf (((ControlHandlers.calls .noop events).map eventHostMessage).map HostCallChip.channel.pulledValue) msg := by
  constructor
  · rw [halt,(ControlHandlers.halt_ledgers run.1 data).1]
    simp only [ControlHandlers.haltRows,List.map_map,Function.comp_def,HostHaltChip.populate]
  · rw [noop,ControlHandlers.noop_ledger]
    exact (guarded_pull_sum HostCallChip.channel (ControlHandlers.noopRows events) id msg).trans (by simp [ControlHandlers.noopRows])

private theorem ctrl_sizes :
    (halt (ctx := ctx) run data).length = (ControlHandlers.haltTable run.1 data).length ∧
      (noop (ctx := ctx) run data).length = (ControlHandlers.noopTable run.1 data).length := by
  constructor
  · rw [halt,(ControlHandlers.halt_ledgers run.1 data).1,List.length_map,List.length_map]
    exact (List.length_map ..).symm
  · rw [noop,ControlHandlers.noop_ledger,List.length_map,guardedRows_length]
    exact (ControlHandlers.tables_checked run.1 data).2.2.2.2.2.2.1.symm

private theorem occurrence_fit {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets) :
    hostCallSites (ctx := ctx) run.1 data packets < SP1Prime := by
  obtain ⟨_, h, lens, _⟩ := HintHandlers.tables_heights run.1 data
  obtain ⟨_,_,_,_,_,haltBound,_,noopBound⟩ := ControlHandlers.tables_checked run.1 data
  have hi := (lens false).2
  have lo := (lens true).2
  have callBound := demandHeight_le_pow (exponent := 21) ((List.length_filterMap_le MixedSyscallTable.eventCall? events).trans run.1.work.1)
  have writeBound := demandHeight_le_pow (exponent := 21) ((WriteObservations.packets_length collected).le.trans (List.countP_le_length.trans run.1.work.1))
  have banks (d : Bool) : CommitBanks.declarationSites (WriteMixedHostTables.bankRows run.1 d) ≤ 2 * 2^21 := by
    apply (CommitBanks.declarationSites_le_twice _).trans
    apply Nat.mul_le_mul_left
    rw [(CommitBanks.rows_origins (WriteMixedHostTables.bankRows_eq run.1 d)).length_eq]
    exact (List.length_filterMap_le ..).trans run.1.work.1
  have p := banks false
  have q := banks true
  unfold hostCallSites
  apply lt_trans ?_ pow25_lt_sp1Prime
  omega

private theorem physical_paid {packets : List WriteObservations.Packet}
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (hint : ProverHint SP1Field) (b : Block) (auth : b.FromPackets events packets data) :
    let cpu := (MixedSyscallTable.table mixed data hint (WriteMixedSourceTables.heights run routed).ecall).interactionsWith HostCallChip.channel.toRaw
    let receivers := MixedHostCallTables.handlers.flatMap fun h => (MixedHostCallTables.table run routed data h).interactionsWith HostCallChip.channel.toRaw
    CheckedLedger (cpu ++ receivers ++ b.packet.interactionsWith HostCallChip.channel.toRaw) (hostCallSites (ctx := ctx) run.1 data packets) := by
  intro cpu receivers
  obtain ⟨fit, packet⟩ := auth
  obtain ⟨pc, ps⟩ := WritePacket.call_receipts run.1 collected data fit
  rw [← packet] at pc ps
  obtain ⟨ec, es⟩ := MixedSyscallTable.host_receipts run.1 routed data hint (WriteMixedSourceTables.heights run routed).ecall
  obtain ⟨hs,hc,_⟩ := HintHandlers.callLedger_receipts run.1 data
  have bc (d : Bool) := (CommitBanks.callLedger_receipts d (WriteMixedHostTables.bankRows run.1 d) data (WriteMixedHostTables.bankLaneFits run.1 d)).1
  obtain ⟨haltCount,noopCount⟩ := ctrl_sizes (ctx := ctx) run data
  have groups := receiver_groups (ctx := ctx) run routed data
  have equal : (cpu ++ receivers ++ b.packet.interactionsWith HostCallChip.channel.toRaw).Perm _ :=
    (groups.append_left cpu).append_right (b.packet.interactionsWith HostCallChip.channel.toRaw)
  apply CheckedLedger.of_perm _ equal
  apply CheckedLedger.of_size_lt
  · simp only [List.length_append,show cpu.length = _ from ec,pc,hc,haltCount,noopCount,bank,bc,hostCallSites]
    omega
  · exact occurrence_fit (ctx := ctx) run data collected
  intro msg
  obtain ⟨haltPaid,noopPaid⟩ := ctrl_spent (ctx := ctx) run data msg
  have all := HostCallChip.channel.logUp_unit_of_perm (.refl (events.filterMap MixedSyscallTable.eventCall?)) msg
  have partition := MixedSyscallTable.receiver_partition run.1.1.2 msg
  change balanceOf ((events.filterMap MixedSyscallTable.eventCall?).map HostCallChip.channel.pulledValue) msg = _ at partition
  rw [balanceOf_append,partition] at all
  simp only [balanceOf_append,show balanceOf cpu msg = _ from es msg,hs,haltPaid,noopPaid,bank_spent (ctx := ctx) run data,ps]
  linear_combination all

/-- Full HostCall funding before and after regeneration of the genuine spatial Byte providers. -/
theorem compiled_host_call
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {rows : List MixedCompiledRow}
    (route : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) {original : WriteProbe.AccessInventory.Source → Table SP1Field} {reg}
    (cert : b.Certified ctx original reg) (auth : b.FromPackets events packets data) :
    let native : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events := execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds route data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx native.1 route data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith HostCallChip.channel.toRaw) (hostCallSites (ctx := ctx) native.1 data packets) ∧
      ∀ typed, CheckedLedger ((ByteFunding.replace ctx full typed).interactionsWith HostCallChip.channel.toRaw) (hostCallSites (ctx := ctx) native.1 data packets) := by
  intro native initial ordered spatial event full
  have shape := compiled_host_call_geometry execution bounds route data hint packets prepared b cert
  have paid := physical_paid (ctx := ctx) native route data collected hint b auth
  have complete : CheckedLedger (full.interactionsWith HostCallChip.channel.toRaw) (hostCallSites (ctx := ctx) native.1 data packets) := shape.symm ▸ paid
  exact ⟨complete,fun typed => (ByteFunding.other_ledger ctx full typed HostCallChip.channel.toRaw (ne_of_apply_ne RawChannel.name (by decide))).symm ▸ complete⟩

end SP1Clean.Export.NativeShard.SpatialReads
