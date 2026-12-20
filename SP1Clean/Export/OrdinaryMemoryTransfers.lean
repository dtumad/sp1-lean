module

public import SP1Clean.Export.WriteGeneratedRamSources
import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape

/-! # Scheduled Memory transfers on generated ordinary instruction rows

The exact A/B/C reader and the optional aligned RAM word are permutations of the stamped
predecessors in chronological order. The proof preserves every register alias and derives
each compressed previous timestamp from the scheduler's window refresh.
-/

public section

open Clean

namespace SP1Clean.Export.OrdinaryMemoryTransfers

open Circuit Air.Flat Channels Semantics Soundness TraceGen FormalModel.Shard
open TraceGen.OrdinaryMemory Semantics Machine

private theorem previous_window {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress)
    (r : MemRecordEntry) (used : r ∈ result.routed.predecessors) (small : r.addr < 32) :
    r.clk / 2 ^ 24 = base / 2 ^ 24 := by
  rw [compileInstructionEvent?_predecessors projected made] at used
  obtain ⟨t, present, rfl⟩ := List.mem_map.mp used
  have stamped : t ∈ (scheduleAccessPlan frontier base result.plan).stampedTouches := by
    simpa only [CompiledInstructionEvent.stamped, compileInstructionEvent?_schedule made] using present
  have planned : t.touch ∈ result.plan :=
    (compileInstructionEvent?_stamped_touches made) ▸ List.mem_map_of_mem present
  have kind := (instructionAccessPlan_wellFormed (compileInstructionEvent?_accessPlan_generated projected made)).locKind _ planned
  cases loc : t.touch.loc with
  | reg idx =>
    have role : t.touch.slot ≠ .ram := by intro h; simp [h, loc, AccessSlot.Accepts] at kind
    exact (scheduleAccessPlan_register_window phase.window stamped loc role).1
  | ram cell =>
    have valid := canonical _ present
    rw [loc] at valid
    exact False.elim (valid.1.not_gt (by simpa only [operandPredecessor, loc, MemLoc.busAddress] using small))

/-- Full prior words and clocks on the register adapter of one generated ordinary event,
in its physical A/B/C order. -/
theorem generated_register_priors {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress)
    (valid : result.routed.id.Valid result.routed.event) (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let id := result.routed.id
    let e := result.routed.event
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    WriteProbe.OrdinarySources.registerPriors (r.toChipRow evaluation).view =
      (registerEntries result.routed).reverse.map MemRecordEntry.toMemoryMsg := by
  intro id e cells r
  obtain ⟨state, adapter⟩ := GeneratedInstructionView.of_cells id e evaluation cells
    ((installedInstruction id).rowInput_buildRow (InstalledInstructionTables.activeInput id e) data evaluation hint)
  have coords := (compileInstructionEvent?_coordinates made).1
  apply registerPriors_eq id e valid _ state adapter (coords ▸ phase)
  intro record member
  have small := registerEntries_small id e valid record member
  refine ⟨small, ?_⟩
  change record.clk / 2 ^ 24 = result.routed.clock / 2 ^ 24
  rw [coords]
  exact previous_window projected made phase canonical _ (registerEntries_subset _ member) small

/-- Every physical prior of this genuine compiled instruction is the full field encoding
of a stamped transfer, with exactly one occurrence for each scheduled role. -/
theorem priors {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress)
    (valid : result.routed.id.Valid result.routed.event) (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let id := result.routed.id
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id result.routed.event) data hint
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    (row.consumedMemoryMessages evaluation).Perm
      (result.stamped.map fun t => (operandPredecessor t).toMemoryMsg) := by
  intro id cells row
  let e := result.routed.event
  let v := (row.toChipRow evaluation).view
  have decoded := (installedInstruction id).rowInput_buildRow (InstalledInstructionTables.activeInput id e) data evaluation hint
  have adapter := (GeneratedInstructionView.of_cells id e evaluation cells decoded).2
  have real := InstalledInstructionTables.active_is_real id e valid data evaluation hint
  have checked := active_constraints id e valid data evaluation hint
  have shape := (OrdinaryMemory.active id row evaluation rfl checked real (adapter ▸ event_imm id e valid)).1
  have physical : WriteProbe.OrdinarySources.registerPriors v = _ :=
    generated_register_priors projected made phase canonical valid data evaluation hint
  have ram := WriteSourceRegistry.generated_ram_priors id e valid data evaluation hint
  rw [shape, opened]
  change (_ ++ WriteProbe.OrdinarySources.registerPriors v).Perm _
  rw [physical, ram]
  have chron : result.stamped.map (fun t => (operandPredecessor t).toMemoryMsg (p := SP1Prime)) =
      result.routed.predecessors.map MemRecordEntry.toMemoryMsg := by
    rw [compileInstructionEvent?_predecessors projected made, List.map_map]
    rfl
  rw [chron, split_predecessors result.routed, List.map_append, List.map_map]
  exact ((List.reverse_perm _).map _).append_left _

end SP1Clean.Export.OrdinaryMemoryTransfers
