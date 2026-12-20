module

public import SP1Clean.Export.OrdinaryMemoryGrounding
import SP1Clean.Proofs.Completeness.OrdinaryPostValue
import SP1Clean.Proofs.Completeness.UntouchedMemory
import SP1Clean.Proofs.Completeness.CompiledProgramOpcode

/-! # Replaying the constructed ordinary AIR row on its source and target

The public ROM and the actual plan ground the native instruction. The deterministic Sail
successor then constrains every register and RAM word the constructed table posts.
-/

public section

open Clean

namespace SP1Clean.Export.OrdinaryMemoryTransfers

open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open TraceGen.OrdinaryMemory

private theorem pc_lt (id : InstructionChipId) (e : id.Event) (valid : id.Valid e) :
    (RoutedEvent.mk id e).pc < 2 ^ 48 := by
  cases id <;> first | exact valid.pc_lt | exact valid.1.pc_lt | exact valid.1.toITypeWellFormed.pc_lt

private theorem generated_pc {base pc : ℕ} (v : Trace.RowView SP1Field) (state : v.state = cpuStateCols base pc)
    (fit : pc < 2 ^ 48) : rcvPcOf (stateAccess v) = BitVec.ofNat 64 pc := by
  simp only [rcvPcOf, stateAccess, state, cpuStateCols_pc_zero, cpuStateCols_pc_one, cpuStateCols_pc_two,
    Nat.shiftRight_eq_div_pow, pcBitsOfVals]
  congr 1
  repeat' rw [ZMod.val_natCast_of_lt (by have := Fact.out (p := 2 ^ 25 < SP1Prime); omega)]
  omega

/-- Replay needs no local soundness assumptions from the caller. All input, ROM, Memory,
and routing premises follow from the compiled event at the actual ordinary step. -/
theorem replay {image : ProgramImage} (imageValid : image.Valid)
    {source target : ExecutionState} (step : ExecutionStep (policy SP1Prime image) image.program source .ordinary target)
    (configured : SailConfigured source.sail) (loaded : RomLoaded image.program source.sail)
    (encoded : ordinaryEncodedAt image.program source.sail)
    {view : SP1TransitionView} {frontier : AccessFrontier} {result : CompiledInstructionEvent}
    (projected : projectSP1Transition? image.program ⟨source.sail, ⟨.ordinary, target.sail⟩⟩ = some view)
    (made : compileInstructionEvent? view frontier source.clock = some result) (phase : activeClockPhase source.clock)
    (canonical : ∀ t ∈ result.stamped, t.touch.loc.CanonicalAddress)
    (listed : InstructionProgram.message result.routed.id result.routed.event ∈ image.programRows)
    (valid : result.routed.id.Valid result.routed.event) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let id := result.routed.id
    let cells := (installedInstruction id).buildRow (InstalledInstructionTables.activeInput id result.routed.event) data hint
    let r : DecodedInstructionRow SP1Prime := ⟨supportedChipFor id, cells⟩
    RowWiring (r.toChipRow data).view (r.ordinaryRowFacts data) ∧
      RowEffect image.program (r.toChipRow data).view source.sail target.sail ∧
      MemoryPullsBound (r.ordinaryRowFacts data) source.sail := by
  intro id cells r
  let e := result.routed.event
  let actual := InstalledInstructionTables.activeInput id e
  have plan := compileInstructionEvent?_accessPlan_generated projected made
  have runs := ordinary_plan_values step configured loaded encoded projected plan
  have pulls := pulls_source projected made phase canonical valid runs data data hint
  have decoding := generated_decode imageValid id e valid (InstructionEvent.compiled_opcode_mem projected made) listed data hint
  have state := (GeneratedInstructionView.of_cells id e data cells ((installedInstruction id).rowInput_buildRow actual data data hint)).1
  have atPc := generated_pc (r.toChipRow data).view state (pc_lt id e valid)
  have coords := (compileInstructionEvent?_coordinates made).2
  change result.routed.pc = _ at coords
  change rcvPcOf (stateAccess (r.toChipRow data).view) = BitVec.ofNat 64 result.routed.pc at atPc
  rw [coords, BitVec.ofNat_toNat, BitVec.setWidth_eq] at atPc
  have pc : source.sail.regs.get? LeanRV64D.Register.PC = some (rcvPcOf (stateAccess (r.toChipRow data).view)) := by
    rw [atPc]
    exact (projectSP1Transition?_components projected).1
  have actualStep : SailStep source.sail target.sail := by cases step with | ordinary _ _ normal _ => exact normal.sailStep
  obtain ⟨wiring, effect⟩ := effect_of_pulls id e valid data hint configured loaded actualStep decoding pc pulls
  exact ⟨wiring, effect, pulls⟩

end SP1Clean.Export.OrdinaryMemoryTransfers
