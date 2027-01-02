module

public import SP1Clean.Export.WriteGeneratedHostSources
public import SP1Clean.Proofs.Completeness.OrdinaryRegisterLedger
import SP1Clean.Proofs.Completeness.OrdinaryMemoryMessageShape
import SP1Clean.Export.WriteSourceGrounding

/-! # Original register receipts from compiled ordinary instructions

The registered circuit view recovers the exact compiler inputs for every ordinary instruction.
A genuine scheduled register access recovers its pre-refresh timestamp from SP1's compressed
timestamp columns, including register aliases at different offsets of the same instruction.
-/

public section

open Clean

namespace SP1Clean.Export.WriteSourceRegistry

open Circuit Air.Flat Channels Soundness Machine Semantics TraceGen FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory Semantics TraceGen.OrdinaryMemory

private theorem event_registerRows (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (v : Trace.RowView SP1Field) (state : v.state = cpuStateCols (RoutedEvent.mk id e).clock (RoutedEvent.mk id e).pc)
    (adapter : v.adapter = GeneratedInstructionView.eventAdapter id e) (r : MemRecordEntry)
    (used : r ∈ (RoutedEvent.mk id e).predecessors) (small : r.addr < 32) :
    ∃ offset ≤ 4, packedRegister (RoutedEvent.mk id e).clock offset r ∈ registerPriors v := by
  apply registerPriors_mem id e valid v state adapter
  rw [split_predecessors] at used
  rcases List.mem_append.mp used with atRam | reg
  · obtain ⟨ram, present, rfl⟩ := List.mem_map.mp atRam
    have lower : 2 ^ 16 ≤ ram.addr := by
      have found := Option.mem_toList.mp present
      cases id <;> simp only [RoutedEvent.memoryEvent?, reduceCtorEq] at found
      all_goals cases Option.some.inj found
      all_goals first | exact valid.1.addr_ge | exact valid.addr_ge
    change ram.addr / 8 * 8 < 32 at small
    omega
  · exact reg

private theorem generated_clock (view : Trace.RowView SP1Field) (base pc : ℕ) (state : view.state = cpuStateCols base pc) :
    let incoming := statePullOfView view
    (incoming.clk_high, incoming.clk_low) = (((base / 2 ^ 24 : ℕ) : SP1Field), ((base % 2 ^ 24 : ℕ) : SP1Field)) := by
  dsimp only [statePullOfView, stateAccess]
  rw [state, cpuStateCols_clk_high, cpuStateCols_clk_0_16, cpuStateCols_clk_16_24, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  congr 1
  exact (by exact_mod_cast congrArg (Nat.cast (R := SP1Field)) (show base % 2 ^ 16 + base / 2 ^ 16 % 256 * 65536 = base % 2 ^ 24 by omega))

/-- A genuine Memory predecessor of a built ordinary instruction publishes a private receipt
at the canonical clock carried by the original executor event. -/
theorem ordinary_receipt_at_event (id : InstructionChipId) (e : id.Event) (data : ProverData SP1Field) (cells : Array SP1Field)
    (decoded : (installedInstruction id).rowInput (Environment.fromArray cells data) = InstalledInstructionTables.activeInput id e)
    {prior : MemoryMsg SP1Field} (consumed : prior ∈ (⟨supportedChipFor id, cells⟩ : DecodedInstructionRow SP1Prime).consumedMemoryMessages data) :
    let base := (RoutedEvent.mk id e).clock
    (1, AccessSupply.atClock (((base / 2 ^ 24 : ℕ) : SP1Field), ((base % 2 ^ 24 : ℕ) : SP1Field)) prior) ∈
      rowRecords (.ordinary id) (Environment.fromArray cells data) := by
  have clock := generated_clock _ _ _ (GeneratedInstructionView.of_cells id e data cells decoded).1
  have receipt := ordinary_row_predecessor id data cells consumed
  change (1, AccessSupply.atClock (_, _) prior) ∈ _ at receipt
  dsimp only at clock ⊢
  rw [← clock]
  exact receipt

private theorem generated_register_entry (id : InstructionChipId) (events : List id.Event)
    {e : id.Event} (used : e ∈ events) (valid : id.Valid e) {r : MemRecordEntry}
    (entry : r ∈ (RoutedEvent.mk id e).predecessors) (small : r.addr < 32)
    (window : r.clk / 2 ^ 24 = (RoutedEvent.mk id e).clock / 2 ^ 24) (phase : activeClockPhase (RoutedEvent.mk id e).clock)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    let base := (RoutedEvent.mk id e).clock
    ∃ cells ∈ (InstalledInstructionTables.table id events data hint fit).table,
      (1, AccessSupply.atClock (((base / 2 ^ 24 : ℕ) : SP1Field), ((base % 2 ^ 24 : ℕ) : SP1Field)) r.toMemoryMsg) ∈
        rowRecords (.ordinary id) (Environment.fromArray cells evaluation) := by
  intro base
  let original := InstalledInstructionTables.table id events data hint fit
  let input := InstalledInstructionTables.activeInput id e
  let c := installedInstruction id
  let cells := c.buildRow input original.data hint
  have inTable : cells ∈ original.table := by
    apply List.mem_map_of_mem (f := fun x => c.buildRow x original.data hint)
    exact List.mem_append_left _ (List.mem_map_of_mem used)
  let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
  let view := (row.toChipRow evaluation).view
  have checked := active_constraints id e valid original.data evaluation hint
  obtain ⟨state, adapter⟩ := GeneratedInstructionView.of_cells id e evaluation cells (c.rowInput_buildRow input original.data evaluation hint)
  have sameState : view.state = cpuStateCols base (RoutedEvent.mk id e).pc := state
  have sameAdapter : view.adapter = GeneratedInstructionView.eventAdapter id e := adapter
  obtain ⟨offset, delta, present⟩ := event_registerRows id e valid view sameState sameAdapter r entry small
  rw [packedRegister_canonical r small window phase delta] at present
  have pulls := (OrdinaryMemory.active id row evaluation rfl checked
    (InstalledInstructionTables.active_is_real id e valid original.data evaluation hint)
    (sameAdapter ▸ event_imm id e valid)).1
  have consumed : packedRegister (RoutedEvent.mk id e).clock offset r ∈ row.consumedMemoryMessages evaluation := by
    rw [pulls, opened]
    exact List.mem_append_right _ present
  exact ⟨cells, inTable, ordinary_receipt_at_event id e evaluation cells (c.rowInput_buildRow input original.data evaluation hint) consumed⟩

/-- Every register predecessor of a compiled ordinary instruction occurs with unit weight in
that instruction's original built table, with its true previous high window and incoming CPU clock. -/
theorem generated_ordinary_register {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    {touch : StampedTouch} (used : touch ∈ result.stamped) {index : BitVec 5} (reg : touch.touch.loc = .reg index)
    (events : List result.routed.id.Event) (bucket : result.routed.event ∈ events) (valid : result.routed.id.Valid result.routed.event)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) (fit) :
    ∃ cells ∈ (InstalledInstructionTables.table result.routed.id events data hint fit).table,
      (1, compiledReadback base (.ofStamped base touch)) ∈ rowRecords (.ordinary result.routed.id) (Environment.fromArray cells evaluation) := by
  have scheduled := compileInstructionEvent?_schedule made
  have stamped : touch ∈ (scheduleAccessPlan frontier base result.plan).stampedTouches := by
    simpa only [CompiledInstructionEvent.stamped, scheduled] using used
  have planned : touch.touch ∈ result.plan := (compileInstructionEvent?_stamped_touches made) ▸ List.mem_map_of_mem used
  have kind := (instructionAccessPlan_wellFormed (compileInstructionEvent?_accessPlan_generated projected made)).locKind _ planned
  have role : touch.touch.slot ≠ .ram := by intro h; simp [h, reg, AccessSlot.Accepts] at kind
  have prior := (scheduleAccessPlan_register_window phase.window stamped reg role).1
  have small : (operandPredecessor touch).addr < 32 := by
    simpa only [operandPredecessor, reg, MemLoc.busAddress] using index.isLt
  have entry : operandPredecessor touch ∈ result.routed.predecessors :=
    (compileInstructionEvent?_predecessors projected made) ▸ List.mem_map_of_mem used
  have time := (compileInstructionEvent?_coordinates made).1
  have result := generated_register_entry result.routed.id events bucket valid entry small
    (by rw [show (RoutedEvent.mk result.routed.id result.routed.event).clock = base from time]; exact prior)
    (time ▸ phase) data evaluation hint fit
  rwa [show (RoutedEvent.mk _ _).clock = base from time] at result

end SP1Clean.Export.WriteSourceRegistry
