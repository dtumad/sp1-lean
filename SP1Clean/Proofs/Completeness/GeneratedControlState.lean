module

public import SP1Clean.Proofs.Completeness.GeneratedInstructionState
import ToClean.Air.GuardedOutput
import Mathlib.Tactic.IntervalCases

/-! # Generated control-flow State edges

JAL, JALR, and BRANCH publish the PC computed by their own witness programs. Reading
the bundled prover postconditions on the installed receipt rows identifies their exact
three PC limbs at any evaluation of the committed trace.
-/

public section

open Clean

namespace SP1Clean.TraceGen.GeneratedInstructionView
open Circuit Air.Flat Channels Soundness Machine Semantics

private abbrev targetLimbs (n : ℕ) : Vector SP1Field 3 :=
  #v[(Word.ofNat n)[0],(Word.ofNat n)[1],(Word.ofNat n)[2]]

private theorem active_post (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let c := installedInstruction id
    let i := InstalledInstructionTables.activeInput id e
    c.circuit.ProverSpec i (c.rowOutput (.fromArray (c.buildRow i data hint) evaluation)) hint :=
  (installedInstruction id).buildRow_proverSpec _ _ _ _ ((InstalledInstructionTables.compiler id).active_valid e valid data hint)

private theorem jal_next (e : JTypeEvent) (valid : InstructionChipId.jal.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let cells := (installedInstruction .jal).buildRow (InstalledInstructionTables.activeInput .jal e) data hint
    ((supportedChipFor .jal).decodeRow evaluation cells).view.next_pc = targetLimbs e.jalTarget := by
  intro cells
  let cols : JalChip.Columns SP1Field := (installedInstruction .jal).rowOutput (.fromArray cells evaluation)
  have post : JalChip.GeneratedTarget (e.toJalInputs (p := SP1Prime)) cols := active_post .jal e valid data evaluation hint
  have word := post.trans (JalChip.jumpTargetWord_toJalInputs valid.1.pc_lt)
  exact congrArg (fun w : Word SP1Field => #v[w[0],w[1],w[2]]) word

private theorem cleared_limbs (n : ℕ) :
    #v[(Word.ofNat (p := SP1Prime) n)[0] - ((n % 2 : ℕ) : SP1Field),
       (Word.ofNat n)[1],(Word.ofNat n)[2]] = targetLimbs (n - n % 2) := by
  have low : n % 2 ≤ n % 65536 := by omega
  have zero : n % 65536 - n % 2 = (n - n % 2) % 65536 := by omega
  have one : n / 65536 = (n - n % 2) / 65536 := by omega
  have two : n / 4294967296 = (n - n % 2) / 4294967296 := by omega
  apply Vector.ext
  intro k hk
  interval_cases k
  · exact (Nat.cast_sub (R := SP1Field) low).symm.trans (congrArg (fun a : ℕ => (a : SP1Field)) zero)
  · exact congrArg (fun a : ℕ => ((a % 65536 : ℕ) : SP1Field)) one
  · exact congrArg (fun a : ℕ => ((a % 65536 : ℕ) : SP1Field)) two

private theorem jalr_next (e : ITypeEvent) (valid : InstructionChipId.jalr.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let cells := (installedInstruction .jalr).buildRow (InstalledInstructionTables.activeInput .jalr e) data hint
    ((supportedChipFor .jalr).decodeRow evaluation cells).view.next_pc = targetLimbs (e.jalrTarget - e.jalrTarget % 2) := by
  intro cells
  let cols : JalrChip.Columns SP1Field := (installedInstruction .jalr).rowOutput (.fromArray cells evaluation)
  have post : JalrChip.GeneratedTarget (e.toJalrInputs (p := SP1Prime)) cols := active_post .jalr e valid data evaluation hint
  have word := post.1.trans (JalrChip.jumpTargetWord_toJalrInputs e)
  have bit := (post.2 rfl).trans (JalrChip.lsbBit_toJalrInputs e)
  change #v[cols.add_operation.value[0] - cols.lsb,cols.add_operation.value[1],cols.add_operation.value[2]] = _
  rw [word, bit]
  exact cleared_limbs _

private theorem branch_next (e : ITypeEvent) (valid : InstructionChipId.branch.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let cells := (installedInstruction .branch).buildRow (InstalledInstructionTables.activeInput .branch e) data hint
    ((supportedChipFor .branch).decodeRow evaluation cells).view.next_pc = targetLimbs e.branchNextPc := by
  intro cells
  let i := e.toBranchInputs (p := SP1Prime)
  let cols : BranchChip.Columns SP1Field := (installedInstruction .branch).rowOutput (.fromArray cells evaluation)
  have post : BranchChip.GeneratedTarget i cols := active_post .branch e valid data evaluation hint
  have selected : #v[cols.next_pc[0],cols.next_pc[1],cols.next_pc[2]] =
      BranchChip.committedNextPc i (BranchChip.populateBranching i) := by
    apply Vector.ext
    intro k hk
    interval_cases k
    · exact post 0
    · exact post 1
    · exact post 2
  rw [show BranchChip.populateBranching i = _ from populateBranching_toBranchInputs valid.2.1] at selected
  exact selected.trans (committedNextPc_toBranchInputs valid.2.1 valid.1.pc_lt)

private theorem selected_push (clock pc target : ℕ) (view : Trace.RowView SP1Field)
    (same : view.state = cpuStateCols clock pc) (next : view.next_pc = targetLimbs target) :
    statePushOfView view = (StateRecord.selected clock target 8).toMessage := by
  unfold statePushOfView stateAccess StateRecord.toMessage
  rw [StateMsg.mk.injEq]
  simp [next,same,targetLimbs,cpuStateCols_clk_high,Nat.shiftRight_eq_div_pow,clkLow_eq,
    StateRecord.canonical,StateRecord.selected,Word.ofNat_limb0,Word.ofNat_limb1,Word.ofNat_limb2]

/-- The State push of an installed, generated receipt row contains the exact raw clock
and selected PC of its routed event, for every ordinary instruction chip. -/
theorem pushed (id : InstructionChipId) (e : id.Event) (valid : id.Valid e)
    (data evaluation : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let r := RoutedEvent.mk id e
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id e) data hint
    statePushMessage ((supportedChipFor id).decodeRow evaluation cells) = (r.rawPushState.toMessage : StateMsg SP1Field) := by
  intro r cells
  have state := (of_cells id e evaluation cells ((installedInstruction id).rowInput_buildRow _ data evaluation hint)).1
  by_cases j : id = .jal
  · subst id
    exact selected_push e.clk e.pc e.jalTarget _ state (jal_next e valid data evaluation hint)
  by_cases jr : id = .jalr
  · subst id
    exact selected_push e.clk e.pc _ _ state (jalr_next e valid data evaluation hint)
  by_cases b : id = .branch
  · subst id
    exact selected_push e.clk e.pc _ _ state (branch_next e valid data evaluation hint)
  exact straight_pushed id e data evaluation hint j jr b

end SP1Clean.TraceGen.GeneratedInstructionView
