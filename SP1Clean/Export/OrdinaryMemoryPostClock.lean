module

import SP1Clean.Export.OrdinaryMemoryGrounding
public import SP1Clean.Proofs.Completeness.OrdinaryPostHeaders
import SP1Clean.Proofs.Completeness.OrdinaryPortSchedule
import SP1Clean.Export.OrdinaryMemoryTransfers
public import SP1Clean.Proofs.Completeness.MemoryHistory

/-! # Complete addresses and clocks of constructed ordinary Memory outputs

The registered CPU state supplies the high and low clock limbs. The actual stamped RAM/C/B/A
schedule locates the current record on each port, including repeated references to one register.
-/

public section

open Clean

namespace SP1Clean.Export.OrdinaryMemoryTransfers
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open TraceGen.OrdinaryMemory WriteProbe.OrdinarySources

private theorem current_header (v : Trace.RowView SP1Field) (base pc : ℕ) (phase : activeClockPhase base)
    (state : v.state = cpuStateCols base pc) (t : StampedTouch) :
    newHeader v t.touch.slot.recordOffset (operandPredecessor t).toMemoryMsg =
      header (MemoryHistoryAccess.ofStamped base t).pushedEntry.toMemoryMsg := by
  have window := phase.window
  change base % 2 ^ 24 + 4 < 2 ^ 24 at window
  have delta := t.touch.slot.recordOffset_le_four
  have high : t.current base / 2 ^ 24 = base / 2 ^ 24 := by change (base + _) / _ = _; omega
  have low : t.current base % 2 ^ 24 = base % 2 ^ 24 + t.touch.slot.recordOffset := by change (base + _) % _ = _; omega
  simp only [newHeader, header, state, cpuStateCols_clk_high, clkLow_eq, Nat.shiftRight_eq_div_pow,
    MemoryHistoryAccess.pushedEntry, MemoryHistoryAccess.ofStamped, MemRecordEntry.toMemoryMsg,
    operandPredecessor, high, low, Nat.cast_add]

/-- The generated output list projects to exactly the scheduled addresses and timestamps.
The equality is a permutation because the AIR places the A write last. -/
theorem post_clocks {program : GuestProgram} {located : LocatedTransition} {view : SP1TransitionView}
    {frontier : AccessFrontier} {base : ℕ} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? program located = some view)
    (made : compileInstructionEvent? view frontier base = some result) (phase : activeClockPhase base)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress) (valid : result.routed.id.Valid result.routed.event)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let id := result.routed.id
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id result.routed.event) data hint
    let row : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    ((row.producedMemoryMessages evaluation).map header).Perm
      (result.stamped.map fun t => header (MemoryHistoryAccess.ofStamped base t).pushedEntry.toMemoryMsg) := by
  intro id cells row
  let e := result.routed.event
  let v := (row.toChipRow evaluation).view
  let input := InstalledInstructionTables.activeInput id e
  have decoded := (installedInstruction id).rowInput_buildRow input data evaluation hint
  obtain ⟨state, adapter⟩ := GeneratedInstructionView.of_cells id e evaluation cells decoded
  have coords := (compileInstructionEvent?_coordinates made).1
  have shape := (OrdinaryMemory.active id row evaluation rfl (active_constraints id e valid data evaluation hint)
    (InstalledInstructionTables.active_is_real id e valid data evaluation hint) (adapter ▸ event_imm id e valid)).2
  have hp : v.adapter.imm_b = 0 ∨ v.adapter.imm_c ≠ 0 := adapter ▸ register_ports id e
  rw [shape]
  apply (posted_headers id row evaluation hp).trans
  let f (t : StampedTouch) (offset : ℕ) := newHeader v offset (operandPredecessor t).toMemoryMsg
  have reg : registerPriors v = _ := generated_register_priors projected made phase canonical valid data evaluation hint
  have ram := WriteSourceRegistry.generated_ram_priors id e valid data evaluation hint
  have ramKeys : result.routed.memoryEvent?.toList.map ramEntry = (atPort true result.stamped).map operandPredecessor :=
    compiled_ports projected made valid canonical true
  have regKeys : registerEntries result.routed = (atPort false result.stamped).map operandPredecessor :=
    compiled_ports projected made valid canonical false
  change ((_ ++ ((registerPriors v).zipIdx.map fun (m, j) => newHeader v (4 - j) m))).Perm _
  rw [reg, ram]
  change (((result.routed.memoryEvent?.toList.map _).map _) ++
    (((registerEntries result.routed).reverse.map _).zipIdx.map _)).Perm _
  rw [show result.routed.memoryEvent?.toList.map (fun ram => (ramEntry ram).toMemoryMsg (p := SP1Prime)) =
      (result.routed.memoryEvent?.toList.map ramEntry).map MemRecordEntry.toMemoryMsg by rw [List.map_map]; rfl, ramKeys, regKeys]
  rw [← List.map_reverse]
  simp only [List.zipIdx_map, List.map_map]
  have plan := compileInstructionEvent?_accessPlan_generated projected made
  have slots : result.stamped.map (fun t => t.touch.slot) = instructionAccessSlots view.decoded := by
    change result.stamped.map (PlannedTouch.slot ∘ StampedTouch.touch) = _
    rw [← List.map_map, compileInstructionEvent?_stamped_touches made]
    exact instructionAccessPlan_slots plan
  apply (port_order f _ slots).trans
  exact List.Perm.of_eq (List.map_congr_left (fun t _ => current_header v base _ phase (coords ▸ state) t))

end SP1Clean.Export.OrdinaryMemoryTransfers
