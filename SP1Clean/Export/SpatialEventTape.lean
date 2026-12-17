module

public import SP1Clean.Export.SpatialAllocationSoundness
public import SP1Clean.Semantics.Execution.CheckEventTape
import SP1Clean.Semantics.Execution.ClockDeterminacy
import SP1Clean.Export.SpatialHintWordCharges
import SP1Clean.Soundness.HostHintReadTerminalProjection

/-! # Checking the supplied mixed tape on the allocation-bounded native verifier

The original ECALL table at slot 58 holds every real host call, including HALT. Its predecessor
HALT component admits only padding. Each decoded call fixes its clock and register fields. The
two complete boundary clocks therefore determine where each ordinary retirement belongs between
calls. A candidate can be checked directly against one physical table of any accepted witness.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine NativeCore WriteObservationAssembly WriteSourceRegistry HostHintReadCPU
attribute [local instance 2000] FiniteField.instDecidableEq

/-- Read active host-call observations from the original ECALL columns, including the HALT arm. -/
@[expose] def callsOfRows (rows : List (Array SP1Field)) : List CoreSyscallEvent :=
  let inputs := rows.map fun cells => HostCallLedger.input (Environment.fromArray cells (ProverData.empty SP1Field))
  (inputs.filter fun row => decide (row.is_real = 1)).map syscallEventOfRow

private theorem callsOfRows_eq (table : Table SP1Field) (data : ProverData SP1Field) :
    callsOfRows table.table = (HostCallLedger.activeRows table data).map (fun env => syscallEventOfRow (HostCallLedger.input env)) := by
  simp only [callsOfRows, HostCallLedger.activeRows, List.filter_map, List.map_map, Function.comp_def]
  rfl

variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly
  WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing LocalCore.tables HostLocalCore.tables

private theorem carrier_calls (w : EnsembleWitness (withCumulativeResources ctx))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp)
    (c : GroundingCarrier (cpuBoundary (hostObserver ctx w))) :
    (callsOfRows (originalTable ctx w 58).table).Perm (c.events.filterMap ExecutionEvent.syscall?) := by
  let old := supervisor (observed (hostObserver ctx w))
  let hw := hostWitness old
  have h := replay_inputs ctx w checked fit raw
  have legacy := HostHintReadTerminal.legacy_rows_nil (cpuBoundary (hostObserver ctx w))
    (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ h.checked))
  have rows := (ecall_rows old).trans (supervisor_cells ctx w 58 (by decide))
  have inventory := (c.exhaustive.map ExecutionRow.event).filterMap ExecutionEvent.syscall?
  refine List.Perm.trans (List.Perm.of_eq ?_) inventory.symm
  change callsOfRows (originalTable ctx w 58).table =
    ((LocalCore.executionRows (HostLocalCore.localWitness hw)).map ExecutionRow.event).filterMap ExecutionEvent.syscall?
  rw [LocalCore.executionRows, legacy, ← HostLocalCore.hostCallTable_projection hw, ← rows]
  have ordinary : ((LocalCore.activeInstructionRows (HostLocalCore.localWitness hw)).filterMap
      (fun _ => none (α := CoreSyscallEvent))) = [] := List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simp only [List.map_append, List.filterMap_append, List.map_nil, List.filterMap_map, List.map_map,
    Function.comp_def, ExecutionRow.event, ExecutionEvent.syscall?, ordinary, List.filterMap_nil,
    List.nil_append, List.filterMap_eq_map']
  exact callsOfRows_eq _ _

namespace HostResources

/-- Match the proposed labels to the physical ECALL cells of the supplied allocation-bounded witness. -/
@[expose] def checkTape (w : EnsembleWitness (withAllocationLimit ctx)) (candidate : List ExecutionEvent) : Bool :=
  let table := w.tables[58]'(by rw [← w.same_length, allocation_table_count]; decide)
  EventTape.check ctx.source.clock ctx.target.clock (callsOfRows table.table) candidate

private theorem allocation_cells (w : EnsembleWitness (withAllocationLimit ctx)) :
    (originalTable ctx (readObserver ctx (allocationObserver ctx w)) 58).table =
      (w.tables[58]'(by rw [← w.same_length, allocation_table_count]; decide)).table := by
  let prior := allocationObserver ctx w
  let read := readObserver ctx prior
  have cells : (read.tables.map Table.table)[58]? = (w.tables.map Table.table)[58]? :=
    (readObserver_rows ctx prior ⟨58,by rw [withEventCounter_count]; decide⟩).trans
      (allocationObserver_rows ctx w ⟨58,by rw [table_count]; decide⟩ (by change 109 ≠ 58; decide))
  have a : 58 < read.tables.length := by rw [← read.same_length,withCumulativeResources_count]; decide
  have b : 58 < w.tables.length := by rw [← w.same_length,allocation_table_count]; decide
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
    Option.map_some,Option.map_some] at cells
  exact Option.some.inj cells

/-- For a raw accepting witness the Boolean check recognizes exactly execution of the supplied tape
between the two complete endpoints. The checker uses no candidate ordinary successor or host reply. -/
theorem checkTape_iff (w : EnsembleWitness (withAllocationLimit ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) (candidate : List ExecutionEvent) :
    checkTape ctx w candidate = true ↔ ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image)
      ctx.image.program ctx.source.realize candidate ctx.target.realize := by
  let prior := allocationObserver ctx w
  let read := readObserver ctx prior
  obtain ⟨ok,room,paid⟩ := allocationObserver_valid ctx w checked fit raw
  obtain ⟨okRead,roomRead,paidRead⟩ := readObserver_valid ctx prior ok room paid
  obtain ⟨c,facts,_⟩ := execution_facts ctx read okRead roomRead paidRead
  have path := facts.executes.2
  have calls := carrier_calls ctx read okRead roomRead paidRead c
  rw [allocation_cells ctx w] at calls
  have matchTape := EventTape.check_iff path calls candidate
  exact matchTape.trans ⟨fun same => same ▸ path, fun other => (other.deterministic_of_final_clock path rfl).1⟩

end HostResources
end SP1Clean.Export.NativeShard.SpatialReads
