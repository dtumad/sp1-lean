module

import SP1Clean.Export.MixedInstructionCapacity
public import SP1Clean.Export.WriteMixedExitLedger
public import SP1Clean.Export.WriteGeneratedByteClients
import SP1Clean.Export.WriteHostSourceGrounding

/-! # Original CPU State rows recovered from the mixed supervisor

The ordinary, StateBump, checkpoint and ECALL buckets keep the same input cells
through the wrapper projections. ECALL alone drops its appended host columns.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.MixedCpuState
open Circuit Air.Flat Channels Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteSourceRegistry WriteProbe.AccessInventory WriteMixedSourceTables

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (finish : HostHintQueue.State SP1Field) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (bank : WriteMixedControlTables.Remaining image source target finish)

/-- The projected ordinary decoder sees all twenty-five generated buckets in registry order. -/
theorem ordinary_cells :
    (LocalCore.instructionTables (HostObserved.coreWitness (WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank))).map Table.table =
      InstructionChipId.all.map (fun id => (compiledSource run routed data hint packets (.ordinary id)).table) := by
  rw [WriteSourceRegistry.ordinary_rows]
  apply List.map_congr_left
  intro id _
  exact compiledSource_rows run routed data hint packets finish header
    (WriteMixedHostTables.install run.1 data (WriteMixedFixedResources.install run routed data hint packets
      (WriteMixedControlTables.install run routed data bank))) (.ordinary id)

/-- The control compiler installs the same two physical row lists that the original
State decoder consumes, and ECALL retains exactly its original prefix on every row. -/
theorem system_cells :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    (LocalCore.systemTable (HostObserved.coreWitness w) 1).table = (WriteMixedControlTables.table run routed data .stateBump).table ∧
      (LocalCore.systemTable (HostObserved.coreWitness w) 2).table = (MixedHaltPadding.table source target data).table ∧
      (LocalCore.systemTable (HostObserved.coreWitness w) 3).table =
        (compiledSource run routed data hint packets (.host .ecall)).table.map
          (·.extract 0 (SyscallInstrsChip.component (p := SP1Prime)).width) := by
  intro w
  have total := w.same_length.symm.trans (base_length image source target finish)
  have control (k : WriteMixedControlTables.Index) (j : Fin 4) (n : Fin 58)
      (orig : WriteMixedControlTables.position k = n.val) (system : 55 + j.val = n.val) :
      (LocalCore.systemTable (HostObserved.coreWitness w) j).table = (WriteMixedControlTables.table run routed data k).table := by
    have inside : n.val < w.tables.length := by omega
    have selected := WriteMixedControlTables.original_arrays run routed data hint packets header bank k
    change (w.tables.map Table.table)[WriteMixedControlTables.position k]? = _ at selected
    rw [orig,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at selected
    unfold LocalCore.systemTable
    simp only [system]
    exact (HostObserved.core_rows_before_halt w n _ inside).trans (Option.some.inj selected)
  refine ⟨control .stateBump 1 56 rfl rfl,control .haltPadding 2 57 rfl rfl,?_⟩
  refine (HostLocalCore.hostCallTable_originalRows (hostWitness w)).trans ?_
  rw [ecall_rows w]
  apply congrArg
  exact compiledSource_rows run routed data hint packets finish header _ (.host .ecall)

private theorem decode_length {chips : List (SupportedChip SP1Prime)} {tables : List (Table SP1Field)}
    (aligned : InstructionTablesAligned chips tables) :
    (decodeInstructionTables chips tables).length = (tables.map Table.length).sum := by
  induction aligned with
  | nil => rfl
  | cons _ _ ih => simp only [decodeInstructionTables,List.length_append,List.length_map,List.map_cons,List.sum_cons,ih]

/-- The ordinary and ECALL physical heights include all bucket padding and together
cost at most twice the length of the unpartitioned event tape. -/
theorem fetcher_height :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    (LocalCore.instructionRows (HostObserved.coreWitness w)).length + (LocalCore.systemTable (HostObserved.coreWitness w) 3).length ≤ 2 * events.length := by
  intro w
  have cells := ordinary_cells run routed finish data hint header packets bank
  have counts := congrArg (List.map List.length) cells
  have sys := (system_cells run routed finish data hint header packets bank).2.2
  have call := congrArg List.length sys
  simp only [List.length_map] at call
  have ordinary := decode_length (LocalCore.instructionTables_aligned (HostObserved.coreWitness w))
  change (LocalCore.instructionRows (HostObserved.coreWitness w)).length = _ at ordinary
  change (LocalCore.systemTable (HostObserved.coreWitness w) 3).length = (compiledSource run routed data hint packets (.host .ecall)).length at call
  simp only [List.map_map,Function.comp_def] at counts
  change (LocalCore.instructionTables (HostObserved.coreWitness w)).map Table.length =
    InstructionChipId.all.map (fun id => (compiledSource run routed data hint packets (.ordinary id)).length) at counts
  rw [ordinary,counts,call]
  have paid := fetcher_heights run routed data hint (WriteBoundaryBuild.demandKeys events packets)
  simpa only [instructionFetchers,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,compiledSource] using paid

end SP1Clean.Export.MixedCpuState
