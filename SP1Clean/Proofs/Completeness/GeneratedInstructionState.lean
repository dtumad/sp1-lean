module

public import SP1Clean.Proofs.Completeness.GeneratedInstructionView
public import SP1Clean.Proofs.Completeness.StateInventory
public import SP1Clean.Soundness.TypedState

/-! # CPU State limbs recovered from generated ordinary instruction rows -/

public section

open Clean

namespace SP1Clean.TraceGen.GeneratedInstructionView
open Circuit Air.Flat Channels Soundness Machine Semantics

private theorem canonical_pull (clock pc : ℕ) (view : Trace.RowView SP1Field)
    (same : view.state = cpuStateCols clock pc) :
    statePullOfView view = (StateRecord.canonical clock pc).toMessage := by
  unfold statePullOfView stateAccess StateRecord.toMessage
  rw [StateMsg.mk.injEq]
  simp only [same,cpuStateCols_clk_high,Nat.shiftRight_eq_div_pow,clkLow_eq,StateRecord.canonical]
  simp [cpuStateCols,Nat.shiftRight_eq_div_pow]

/-- Every generated ordinary row, including jumps and branches, consumes the exact
clock and PC split of its own event. The evaluator may use independently assembled data. -/
theorem pulled (id : InstructionChipId) (e : id.Event) (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let r := RoutedEvent.mk id e
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    statePullMessage ((supportedChipFor id).decodeRow evaluation cells) = (r.pullState.toMessage : StateMsg SP1Field) := by
  intro r cells
  exact canonical_pull r.clock r.pc _ (of_cells id e evaluation cells ((installedInstruction id).rowInput_buildRow _ data evaluation hint)).1

private theorem straight_next (id : InstructionChipId) (data : ProverData SP1Field) (cells : Array SP1Field)
    (jal : id ≠ .jal) (jalr : id ≠ .jalr) (branch : id ≠ .branch) :
    let view := ((supportedChipFor id).decodeRow data cells).view
    view.next_pc = #v[view.state.pc[0] + 4,view.state.pc[1],view.state.pc[2]] := by
  cases id <;> first | contradiction | rfl

private theorem fallThrough_push (clock pc : ℕ) (view : Trace.RowView SP1Field)
    (same : view.state = cpuStateCols clock pc)
    (next : view.next_pc = #v[view.state.pc[0] + 4,view.state.pc[1],view.state.pc[2]]) :
    statePushOfView view = (StateRecord.fallThrough clock pc 8).toMessage := by
  unfold statePushOfView stateAccess StateRecord.toMessage
  rw [StateMsg.mk.injEq]
  simp only [next,same,cpuStateCols_clk_high,Nat.shiftRight_eq_div_pow,clkLow_eq,StateRecord.canonical,StateRecord.fallThrough,Nat.cast_add,Nat.cast_ofNat]
  simp [cpuStateCols,Nat.shiftRight_eq_div_pow]

/-- All twenty-two fall-through chips push the uncarried low clock and low PC limbs,
including when both additions cross their canonical limb boundaries. -/
theorem straight_pushed (id : InstructionChipId) (e : id.Event) (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field)
    (jal : id ≠ .jal) (jalr : id ≠ .jalr) (branch : id ≠ .branch) :
    let r := RoutedEvent.mk id e
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    statePushMessage ((supportedChipFor id).decodeRow evaluation cells) = (r.rawPushState.toMessage : StateMsg SP1Field) := by
  intro r cells
  have pattern : r.rawPushState = StateRecord.fallThrough r.clock r.pc 8 := by
    cases id <;> first | contradiction | rfl
  rw [pattern]
  exact fallThrough_push r.clock r.pc _ (of_cells id e evaluation cells ((installedInstruction id).rowInput_buildRow _ data evaluation hint)).1
    (straight_next id evaluation cells jal jalr branch)

end SP1Clean.TraceGen.GeneratedInstructionView
