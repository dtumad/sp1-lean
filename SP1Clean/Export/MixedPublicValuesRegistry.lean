module

public import SP1Clean.Export.MixedHostCallTables
public import SP1Clean.Export.MixedPublicValuesLedger
import SP1Clean.Export.MixedSyscallLedger
public import SP1Clean.Export.WriteGeneratedByteClients
import ToClean.Air.TableEvaluation

/-! # The historical PublicValues channel in the original supervisor

The wrapped ECALL instruction and the sixteen mutable commitment lanes contribute
every occurrence in this 98-table assembly. The other host handlers, resources
and verifier have no sites on this channel.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedHostTables
open Circuit Air.Flat Channels Machine Semantics Soundness TraceGen FormalModel.Shard WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
private theorem resources_silent (w : EnsembleWitness (base image source target finish)) :
    (HostLocalHandoff.resourceTables (hostWitness w)).flatMap (·.interactionsWith publicValuesChannel.toRaw) = [] := by
  let ts := HostLocalHandoff.resourceTables (hostWitness w)
  let usesBus := fun (c : Component SP1Field) =>
    (c.circuit.channels.map RawChannel.arity).contains (publicValuesChannel (p := SP1Prime)).toRaw.arity && (c.circuit.channels.map RawChannel.name).contains (publicValuesChannel (p := SP1Prime)).toRaw.name
  have quiet : (ts.map Table.component).any usesBus = false := by
    dsimp only [ts]
    rw [HostLocalHandoff.resourceTables_components]
    rfl
  apply List.flatMap_eq_nil_iff.mpr
  intro t member
  apply t.interactionsWith_nil_of_channel_not_mem
  intro used
  have hit : usesBus t.component = true := Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr (List.mem_map_of_mem used),List.contains_iff_mem.mpr (List.mem_map_of_mem used)⟩
  have found := List.any_eq_true.mpr ⟨t.component,List.mem_map_of_mem (show t ∈ ts from member),hit⟩
  simp only [quiet,Bool.false_eq_true] at found

variable {events : List ExecutionEvent} {mixed : List MixedCompiledRow}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (finish : HostHintQueue.State SP1Field) (header : SP1PublicIO SP1Field)
    (packets : List WriteObservations.Packet) (bank : WriteMixedControlTables.Remaining image source target finish)

private theorem control_quiet (k : WriteMixedControlTables.Index) : publicValuesChannel.toRaw ∉ (WriteMixedControlTables.component k).circuit.channels := by
  intro used
  have known := List.mem_map_of_mem (f := RawChannel.name) used
  have off : (publicValuesChannel (p := SP1Prime)).toRaw.name ∉ (WriteMixedControlTables.component k).circuit.channels.map RawChannel.name := by
    rcases k with _ | _ | _ | _ | _ | (_|_) <;> exact of_decide_eq_true rfl
  exact off known

private theorem control_silent (k : WriteMixedControlTables.Index) :
    (MixedHostCallTables.table run routed data (.control k)).interactionsWith publicValuesChannel.toRaw = [] := by
  apply Table.interactionsWith_nil_of_channel_not_mem
  change publicValuesChannel.toRaw ∉ (WriteMixedControlTables.table run routed data k).component.circuit.channels
  rw [WriteMixedControlTables.table_component]
  exact control_quiet k

private theorem only_banks {α : Type*} (f : MixedHostCallTables.Handler → List α)
    (quiet : ∀ k, f (.control k) = []) :
    MixedHostCallTables.handlers.flatMap f = ((List.finRange 8).flatMap fun i => f (.commit false i)) ++
      (List.finRange 8).flatMap (fun i => f (.commit true i)) := by
  simp only [MixedHostCallTables.handlers,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    quiet,List.nil_append,List.append_nil]

private theorem bank_rows (d : Bool) :
    (List.finRange 8).flatMap (fun i => (MixedHostCallTables.table run routed data (.commit d i)).interactionsWith publicValuesChannel.toRaw) =
      publicBankLedger run data d := by
  unfold publicBankLedger
  apply List.flatMap_congr
  intro slot _
  rfl

private theorem receiver_banks :
    MixedHostCallTables.handlers.flatMap (fun h => (MixedHostCallTables.table run routed data h).interactionsWith publicValuesChannel.toRaw) =
      publicBankLedger run data false ++ publicBankLedger run data true :=
  (only_banks _ (control_silent run routed data)).trans (congrArg₂ List.append
    (bank_rows run routed data false) (bank_rows run routed data true))

/-- The actual supervisor, including its verifier and all 98 tables, has exactly the
generated ECALL and both padded eight-lane bank ledgers in physical order. -/
theorem supervisor_publicValues :
    (WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank).interactionsWith publicValuesChannel.toRaw =
      historicalLedger run routed data hint := by
  let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
  let host := hostWitness w
  let cpu := MixedSyscallTable.table mixed data hint (WriteMixedSourceTables.heights run routed).ecall
  have historical :=  MixedSyscallLedger.supervisor_prefix .publicValues w
  change w.interactionsWith publicValuesChannel.toRaw = (raw w (.host .ecall)).interactionsWith publicValuesChannel.toRaw ++
    (HostLocalCore.auxiliaryTables host).flatMap (·.interactionsWith publicValuesChannel.toRaw) at historical
  have split : HostLocalHandoff.receiverTables host ++ HostLocalHandoff.resourceTables host = HostLocalCore.auxiliaryTables host :=
    List.take_append_drop _ _
  have ecall : (raw w (.host .ecall)).interactionsWith publicValuesChannel.toRaw = cpu.interactionsWith publicValuesChannel.toRaw := by
    apply Table.interactionsWith_eq_of_rows
    · exact WriteMixedSourceTables.compiledSource_rows run routed data hint packets finish header _ (.host .ecall)
    · rw [raw_registered]
      rfl
  have lanes := MixedHostCallTables.receiver_ledgers run routed data hint finish header packets bank publicValuesChannel.toRaw
  change (HostLocalHandoff.receiverTables host).flatMap (·.interactionsWith publicValuesChannel.toRaw) = _ at lanes
  rw [← split,List.flatMap_append,show (HostLocalHandoff.resourceTables host).flatMap _ = [] from resources_silent w,
    List.append_nil,ecall,lanes,receiver_banks run routed data] at historical
  exact historical.trans (List.append_assoc ..).symm

end SP1Clean.Export.WriteMixedHostTables
