module

public import SP1Clean.Export.WriteGeneratedByteClients
import SP1Clean.Export.SpatialHintReadCapacity
public import SP1Clean.Export.WriteHostSourceGrounding
public import SP1Clean.Export.WriteInstalledControlReceipts
import SP1Clean.Proofs.Completeness.MixedHandlerReceipts
import ToClean.Air.TableEvaluation

/-! # Physical HostCall geometry of the original generated supervisor

The original mixed ECALL is the only producer. The twenty-one consecutive guarded
or unit receiver tables cover HINT, control and the sixteen commitment lanes.
-/

public section

namespace SP1Clean.Export.MixedHostCallTables
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry

/-- One of the twenty-one original handler components in the supervisor. -/
inductive Handler where
  | control (id : WriteMixedControlTables.Index)
  | commit (deferred : Bool) (slot : Fin 8)
  deriving DecidableEq

/-- The original verifier-defined receiver order, with distinct commitment lanes and queue routes. -/
@[expose] def handlers : List Handler :=
  [.control .hintRead,.control .halt,.control .noop] ++ (List.finRange 8).map (.commit false) ++ (List.finRange 8).map (.commit true) ++
    [.control (.hintLength false),.control (.hintLength true)]

private def Handler.position (h : Handler) : Nat :=
  match h with
  | .commit d slot => WriteMixedHostTables.position (.bank d (some slot))
  | .control k => WriteMixedControlTables.position k

private def Handler.component (h : Handler) : Component SP1Field :=
  match h with
  | .commit d slot => WriteMixedHostTables.component (.bank d (some slot))
  | .control k => WriteMixedControlTables.component k

private theorem positions : handlers.map Handler.position = List.range' 63 21 := by decide

private theorem components : handlers.map Handler.component = (HostHintReadHandoff.registeredReceivers (p := SP1Prime)).map (·.component) := rfl

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent} {rows : List MixedCompiledRow}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- The original control, queue, or commitment witness selected for a receiver. -/
@[expose] noncomputable def table (h : Handler) : Table SP1Field :=
  match h with
  | .commit d s => WriteMixedHostTables.table run.1 data (.bank d (some s))
  | .control k => WriteMixedControlTables.table run routed data k

private theorem table_component (h : Handler) : (table run routed data h).component = h.component := by
  cases h with
  | control k => exact WriteMixedControlTables.table_component run routed data k
  | commit d slot => exact WriteMixedHostTables.registered run.1 data (.bank d (some slot))

variable (finish : HostHintQueue.State SP1Field) (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (bank : WriteMixedControlTables.Remaining image source target finish)

private theorem handler_cells (h : Handler) :
    ((WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank).tables.map Table.table)[h.position]? =
      some (table run routed data h).table := by
  cases h with
  | control k => exact WriteMixedControlTables.original_arrays run routed data hint packets header bank k
  | commit d slot =>
    let fixed := WriteMixedFixedResources.install run routed data hint packets (WriteMixedControlTables.install run routed data bank)
    exact WriteMixedHostTables.original_arrays run routed data hint header fixed packets (.bank d (some slot))

private theorem receiver_values (bus : RawChannel SP1Field) (ts sourceTables : List (Table SP1Field)) (generated : Handler → Table SP1Field)
    (reg : ∀ h, (generated h).component = h.component)
    (actual : ts.map Table.table = ((sourceTables.drop 63).take 21).map Table.table)
    (physical : ts.map Table.component = handlers.map Handler.component)
    (cells : ∀ h, (sourceTables.map Table.table)[h.position]? = some (generated h).table) :
    ts.map (·.interactionsWith bus) = handlers.map (fun h => (generated h).interactionsWith bus) := by
  have len : handlers.length = 21 := rfl
  apply List.ext_getElem
  · simpa only [List.length_map] using congrArg List.length physical
  intro i left right
  have ri : i < handlers.length := by simpa using right
  have index : handlers[i].position = 63 + i := by
    have e := List.getElem_of_eq positions (i := i) (by simpa using ri)
    simpa only [List.getElem_map,List.getElem_range',Nat.one_mul] using e
  have hi : i < ts.length := by simpa using left
  have stored := congrArg (fun xs : List (List (Array SP1Field)) => xs[i]?) actual
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_take_of_lt (len ▸ ri),List.getElem?_drop] at stored
  have kept := cells handlers[i]
  rw [index,List.getElem?_map] at kept
  have whereAt := List.getElem_of_eq physical (i := i) (by simpa using hi)
  simp only [List.getElem_map] at whereAt ⊢
  apply Table.interactionsWith_eq_of_rows
  · exact Option.some.inj (stored.trans kept)
  · rw [whereAt,reg]

/-- On any channel the twenty-one physical host receivers contribute the ordered
ledgers of the generated control and commitment tables, with their full padding. -/
theorem receiver_ledgers (bus : RawChannel SP1Field) :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    (HostLocalHandoff.receiverTables (hostWitness w)).flatMap (·.interactionsWith bus) =
      handlers.flatMap (fun h => (table run routed data h).interactionsWith bus) := by
  intro w
  let host := hostWitness w
  have arrays := congrArg (List.take 21 ∘ List.drop 5) (host_arrays w)
  have actual : (HostLocalHandoff.receiverTables host).map Table.table = ((w.tables.drop 63).take 21).map Table.table := by
    have count : (HostHintReadHandoff.receiver (p := SP1Prime) :: HostCallReceivers.available).length = 21 := by decide
    simpa only [host, count, HostLocalHandoff.receiverTables,HostLocalCore.auxiliaryTables,List.map_take,List.map_drop,
      Function.comp_apply,List.drop_drop] using arrays
  have equal := receiver_values bus (HostLocalHandoff.receiverTables host) w.tables (table run routed data)
    (table_component run routed data) actual ((HostLocalHandoff.receiverTables_components host).trans components.symm)
    (handler_cells run routed data hint finish header packets bank)
  exact congrArg List.flatten equal

/-- The supervisor's canonical ledger is the true ECALL table followed by the twenty-one
generated receivers in physical order, with no verifier or resource occurrences. -/
theorem ledger :
    (WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank).interactionsWith HostCallChip.channel.toRaw =
      (MixedSyscallTable.table rows data hint (WriteMixedSourceTables.heights run routed).ecall).interactionsWith HostCallChip.channel.toRaw ++
        (handlers.flatMap fun h => (table run routed data h).interactionsWith HostCallChip.channel.toRaw) := by
  let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
  let host := hostWitness w
  have core := host_protocol_ledger w HostCallChip.channel.toRaw (List.mem_cons_self ..)
  have interface := GroundingResources.sourceInterface (p := SP1Prime) source.host.io.hints (FinalMemoryChecks.checkTables target.sail.memorySnapshot)
  have before := HostLocalHandoff.hostCall_interactions host (HostHintReadLocal.resources_hostCall_silent interface)
  have cpu : (HostLocalCore.hostCallTable host).interactionsWith HostCallChip.channel.toRaw =
      (MixedSyscallTable.table rows data hint (WriteMixedSourceTables.heights run routed).ecall).interactionsWith HostCallChip.channel.toRaw := by
    apply Table.interactionsWith_eq_of_rows
    · exact (ecall_rows w).trans (WriteMixedSourceTables.compiledSource_rows run routed data hint packets finish header _ (.host .ecall))
    · rw [HostLocalCore.hostCallTable_component]
      rfl
  have receivers := receiver_ledgers run routed data hint finish header packets bank HostCallChip.channel.toRaw
  exact core.symm.trans (before.trans (congrArg₂ List.append cpu receivers))

end SP1Clean.Export.MixedHostCallTables
