module

public import SP1Clean.Export.WriteGeneratedByteClients
import SP1Clean.Export.WriteHostSourceGrounding
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Proofs.Completeness.HintHandlerTransfers
import ToClean.Air.TableEvaluation

/-! # Host RAM access funding on the mixed supervisor

Each physical HINT_READ word publishes and consumes the same host access. Only the
continuing and final transfer tables use this channel. Their separately padded heights
count both occurrences, including on disabled rows.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteHostRamLedger
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}

private theorem silent (ts : List (Table SP1Field)) (cs : List (Component SP1Field)) (same : ts.map Table.component = cs)
    (off : cs.all (fun c => !(c.circuit.channels.map RawChannel.name).contains (HostRamAccessChip.channel (p := SP1Prime)).toRaw.name) = true) :
    ts.flatMap (·.interactionsWith HostRamAccessChip.channel.toRaw) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t member
  apply t.interactionsWith_nil_of_channel_not_mem
  intro used
  have quiet := List.all_eq_true.mp off t.component (same ▸ List.mem_map_of_mem member)
  rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)] at quiet
  contradiction

/-- The original public verifier, including its Memory, host and ordinary receipt checks,
has exactly the two word tables' host RAM ledgers. -/
theorem supervisor_ledger (w : EnsembleWitness (base image source target finish)) :
    w.interactionsWith HostRamAccessChip.channel.toRaw = (raw w (.host (.word false))).interactionsWith HostRamAccessChip.channel.toRaw ++
      (raw w (.host (.word true))).interactionsWith HostRamAccessChip.channel.toRaw := by
  let host := hostWitness w
  have reg : HostRamAccessChip.channel.toRaw ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by
    simp [HostLocalCore.registry,HostFinalMemory.sourceChannels,HostFinalMemory.externalChannels]
  have old := host_channel_ledger w HostRamAccessChip.channel.toRaw reg (by decide)
  have fresh : HostRamAccessChip.channel.toRaw ∉ (LocalCore.baseEnsemble (p := SP1Prime) image source).channels :=
    LocalCore.not_mem_baseEnsemble_channels (by decide)
  have split := HostLocalCore.interactions_split_new host HostRamAccessChip.channel.toRaw reg fresh
    (ne_of_apply_ne RawChannel.name (by decide))
    (by simp [HostRamAccessChip.channel,StaticTable.channel,ProgramImage.writePermissionTable,StaticTable.ofRows,Channel.toRaw])
  have wrapper : (HostLocalCore.hostCallTable host).interactionsWith HostRamAccessChip.channel.toRaw = [] := by
    apply Table.interactionsWith_nil_of_channel_not_mem
    rw [HostLocalCore.hostCallTable_component]
    intro used
    change HostRamAccessChip.channel.toRaw ∈ (HostCallChip.elaborated (p := SP1Prime)).channelsWithGuarantees ++ _ at used
    rw [HostCallChip.channelsWithGuarantees_eq] at used
    have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) used)
    change false = true at present
    contradiction
  have receivers := silent _ _ (HostLocalHandoff.receiverTables_components host) rfl
  have rest := silent _ _ (show ((HostLocalHandoff.resourceTables host).drop 2).map Table.component = _ from
    (List.map_drop ..).trans (congrArg (List.drop 2) (HostLocalHandoff.resourceTables_components host))) rfl
  have aux : HostLocalHandoff.receiverTables host ++ HostLocalHandoff.resourceTables host =
      HostLocalCore.auxiliaryTables host := List.take_append_drop _ _
  have resources := List.take_append_drop 2 (HostLocalHandoff.resourceTables host)
  change (HostHintReadLocal.wordTables host ++ _ : List (Table SP1Field)) = _ at resources
  have words : HostHintReadLocal.wordTables host = [raw w (.host (.word false)),raw w (.host (.word true))] := word_tables w
  refine old.symm.trans ?_
  change host.interactionsWith HostRamAccessChip.channel.toRaw = _
  rw [split,wrapper,List.nil_append,← aux,List.flatMap_append,receivers,List.nil_append,← resources,
    List.flatMap_append,rest,List.append_nil,words,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- Both occurrences per padded word transfer. A terminal word is emitted on every HINT_READ. -/
@[expose] def sites (events : List ExecutionEvent) : ℕ :=
  let lengths := events.filterMap HintReadDemand.length?
  2 * (WitnessGeneration.demandHeight (HintReadDemand.continuing lengths) +
    WitnessGeneration.demandHeight lengths.length)

/-- Each four bytes of admitted write work pay for one padded word row and its two
host-RAM occurrences. The charge includes the mandatory final word. -/
theorem twice_sites_le {limits : ResourceLimits} {events : List ExecutionEvent}
    (run : AdmissibleExecution limits SP1Prime image source target events) :
    2 * sites events ≤ limits.writeBytes := by
  have bound := (HintReadCapacity.demand_bounds run.1.2).1
  have paid := run.2.2.1 .writeBytes
  change executionResources _ _ _ _ .writeBytes ≤ limits.writeBytes at paid
  dsimp only [sites]
  omega

variable {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (rest : WriteMixedControlTables.Remaining image source target finish)

/-- The generated supervisor pays its whole host access ledger at the transfer heights
determined by this same execution, independently of the funding of its Byte window. -/
theorem compiled :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets rest
    CheckedLedger (w.interactionsWith HostRamAccessChip.channel.toRaw) (sites events) := by
  intro w
  have cells (last : Bool) : (raw w (.host (.word last))).table = (HintHandlers.transferTable run.1 last data).table := by
    exact WriteMixedSourceTables.compiledSource_rows run routed data hint packets finish header _ (.host (.word last))
  have move (last : Bool) : (raw w (.host (.word last))).interactionsWith HostRamAccessChip.channel.toRaw =
      (HintHandlers.transferTable run.1 last data).interactionsWith HostRamAccessChip.channel.toRaw := by
    apply Table.interactionsWith_eq_of_rows _ _ _ (cells last)
    apply congrArg (fun c : Component SP1Field => c.operations.interactionsWith HostRamAccessChip.channel.toRaw)
    exact raw_registered w (.host (.word last))
  have height (last : Bool) := ((HintHandlers.tables_heights run.1 data).2.2.2 last).1.trans
    (congrArg WitnessGeneration.demandHeight (HintReadTransfers.selected_length run.1 last))
  have count (last : Bool) : ((HintHandlers.transferTable run.1 last data).interactionsWith HostRamAccessChip.channel.toRaw).length =
      (HintHandlers.transferTable run.1 last data).length * 2 := by
    rw [Table.interactionsWith_length]
    exact congrArg _ (HintReadCapacity.widths (p := SP1Prime) last).2.1
  rw [supervisor_ledger,move false,move true]
  apply CheckedLedger.of_size_lt
  · rw [List.length_append,count,count,height,height]
    simp only [sites,Bool.false_eq_true,↓reduceIte]
    omega
  · have cap := twice_sites_le run.1
    change 2 * sites events ≤ SP1Prime - 1 at cap
    exact ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans cap).trans_lt (by decide)
  · have paid (last : Bool) : LogUpBalanced ((HintHandlers.transferTable run.1 last data).interactionsWith HostRamAccessChip.channel.toRaw) :=
      HintReadTransfers.wordTable_hostRam_closed last _ data _
    intro msg
    rw [balanceOf_append,paid false msg,paid true msg,zero_add]

end SP1Clean.Export.WriteHostRamLedger
