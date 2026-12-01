module

public import SP1Clean.Semantics.Execution.ExecutionSnapshot
public import SP1Clean.Semantics.Sail.SailExecuteFrame

/-! # Sparse snapshots around a normal Sail execute stage

An ordinary instruction's fetch, interrupt refresh, retirement decision and final PC/counter
updates are shared by every supported family. The finite stage and finish operations touch only
the register map. A successful official execute stage between their realizations therefore
constructs the complete normally retired state, preserving the execute stage's sparse memory.
-/

@[expose] public section

namespace SP1Clean.Semantics.SailSnapshot
open Sail LeanRV64D LeanRV64D.Functions Machine Soundness.Target Advance TryStepReduction

/-- Prepare the register state on which the official instruction-specific execute function runs. -/
def stageRetirement (source : SailSnapshot) (pc : BitVec 64) : SailSnapshot :=
  capture (retirementPrelude source.skeleton (retirementEnabled source.skeleton) (pc + 4#64)) source.memory

/-- Commit nextPC, the selected 64-bit retirement-counter update, and the cleared event marker. -/
def finishRetirement? (post : SailSnapshot) : Option SailSnapshot := do
  let pc ← post.registers.get? Register.nextPC
  let increment ← post.registers.get? Register.minstret_increment
  let regs := post.registers.insert Register.PC pc
  let regs ← if increment then do
      let value ← post.registers.get? Register.minstret
      pure (regs.insert Register.minstret (BitVec.addInt value 1))
    else pure regs
  pure {post with registers := regs.insert Register.written_event_index none}

private theorem finishRetirement_of_tail {post : SailSnapshot} {target : SailState}
    (init : post.realize.isInitialized)
    (pc : target.regs.get? Register.PC = post.realize.regs.get? Register.nextPC)
    (frame : ∀ r : Register, r ≠ .PC → r ≠ .minstret → r ≠ .written_event_index →
      target.regs.get? r = post.realize.regs.get? r)
    (cycles : target.cycleCount = post.realize.cycleCount)
    (output : target.sailOutput = post.realize.sailOutput)
    (counter : target.regs.get? Register.minstret = (post.realize.regs.get? Register.minstret).map
      (fun value => if (true && post.realize.regs.get Register.minstret_increment (init _)) = true
        then BitVec.addInt value 1 else value))
    (cleared : target.regs.get? Register.written_event_index = some none) :
    finishRetirement? post = some (capture target post.memory) := by
  have present (r : Register) : post.registers.get? r = some (post.registers.get r (init r)) :=
    Std.ExtDHashMap.get?_eq_some_get (init r)
  change target.regs.get? .PC = post.registers.get? .nextPC at pc
  change target.regs.get? .minstret = (post.registers.get? .minstret).map _ at counter
  rw [present] at pc counter
  cases flag : post.registers.get Register.minstret_increment (init _) <;>
    simp only [finishRetirement?, present, flag, bind, Option.bind, pure,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq, capture, SailSnapshot.mk.injEq]
  all_goals
    refine ⟨Std.ExtDHashMap.ext_get? (fun reg => ?_), trivial, cycles.symm, output.symm⟩
    by_cases isPc : reg = .PC
    · subst reg
      simpa only [Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte, cast_eq] using pc.symm
    by_cases isRetired : reg = .minstret
    · subst reg
      simp only [Option.map_some] at counter
      simp only [realize, skeleton, flag, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at counter
      simpa only [Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte, present,
        cast_eq] using counter.symm
    by_cases isMarker : reg = .written_event_index
    · subst reg
      simpa only [Std.ExtDHashMap.get?_insert_self] using cleared.symm
    simpa only [Std.ExtDHashMap.get?_insert, beq_iff_eq, Ne.symm isMarker, Ne.symm isPc,
      Ne.symm isRetired, ↓reduceDIte, realize, skeleton] using (frame reg isPc isRetired isMarker).symm



private theorem refreshedMip_skeleton (source : SailSnapshot) :
    refreshedMip source.realize = refreshedMip source.skeleton := by
  simp only [refreshedMip, realize, skeleton]

private theorem retirementEnabled_skeleton (source : SailSnapshot) :
    retirementEnabled source.realize = retirementEnabled source.skeleton := by
  simp only [retirementEnabled, realize, skeleton]

private theorem staged_realize (source : SailSnapshot) (pc : BitVec 64) :
    (stageRetirement source pc).realize =
      retirementPrelude source.realize (retirementEnabled source.realize) (pc + 4#64) := by
  rw [retirementEnabled_skeleton]
  simp only [stageRetirement, capture, retirementPrelude, refreshedMip_skeleton]
  rfl

/-- Staging a configured source preserves the platform assumptions required by generated Sail. -/
theorem stageRetirement_configured (source : SailSnapshot) (pc : BitVec 64) (cfg : SailConfigured source.realize) :
    SailConfigured (stageRetirement source pc).realize := by
  rw [staged_realize]
  exact SailConfigured.writeNextPC (SailConfigured.writeMinstret (SailConfigured.writeMip cfg _) _) _

/-- A successful instruction-specific Sail action at the staged snapshot constructs the exact
outgoing finite snapshot of the full official `try_step` normal retirement. -/
theorem normal_of_execute {source post : SailSnapshot} {program : GuestProgram} {pc : BitVec 64}
    {word : BitVec 32} {decoded : instruction}
    (cfg : SailConfigured source.realize) (loaded : RomLoaded program source.realize)
    (atPc : source.registers.get? Register.PC = some pc) (fetch : program.fetchWord pc = some word)
    (decode : ConfiguredDecode word decoded)
    (executed : runSail (execute decoded) (stageRetirement source pc).realize =
      .ok (.Retire_Success ()) post.realize)
    (postCfg : SailConfigured post.realize) :
    ∃ final, finishRetirement? post = some final ∧ SailRetiresNormally source.realize final.realize := by
  let s := source.realize
  let prepared : SailState := {s with regs := s.regs.insert Register.mip (refreshedMip s)}
  let increment := retirementEnabled prepared
  let marked : SailState := {prepared with regs := prepared.regs.insert Register.minstret_increment increment}
  have refresh := run_update_mip s cfg.init
  have preparedCfg : SailConfigured prepared := SailConfigured.writeMip cfg _
  have selected : runSail (should_inc_minstret Privilege.Machine) prepared = .ok increment prepared := by
    have actual := run_should_inc_minstret prepared preparedCfg.init Privilege.Machine
    change runSail _ prepared = .ok (retirementEnabled prepared) prepared
    exact (retirementEnabled_of_run actual).symm ▸ actual
  have initialPc : s.regs.get? Register.PC = some pc := atPc
  have preparedPc : prepared.regs.get? Register.PC = some pc := by
    simpa only [prepared, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte] using initialPc
  have markedCfg : SailConfigured marked := SailConfigured.writeMinstret preparedCfg increment
  have ready : StraightLineReady marked word := by
    simpa only [word_reassemble] using SailConfigured.toStraightLineReady preparedCfg increment pc _ _ _ _
      (fetchReady_of_romLoaded program prepared pc word loaded fetch preparedPc)
  have pcValue : marked.regs.get Register.PC (ready.init _) = pc := by
    have found : marked.regs.get? Register.PC = some pc := by
      simpa only [marked, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte] using preparedPc
    rwa [Std.ExtDHashMap.get?_eq_some_get (ready.init _), Option.some.injEq] at found
  have decision : increment = retirementEnabled s := by
    simp only [increment, retirementEnabled, prepared, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte]
  have staged : runSail (LeanRV64D.writeReg Register.nextPC
      (BitVec.addInt (marked.regs.get Register.PC (ready.init _)) 4)) marked =
      .ok () (stageRetirement source pc).realize := by
    rw [Sail.run_writeReg, pcValue]
    rw [staged_realize]
    simp only [marked, prepared, decision, s, retirementPrelude]
    rfl
  obtain ⟨target, _, normal, pc, _, memory, frame, _, cycles, output, counter, cleared⟩ :=
    sailStep_of_ladder_bookkeeping s prepared (stageRetirement source pc).realize post.realize
      word decoded increment refresh selected (by rw [Sail.run_readReg, preparedCfg.priv])
      markedCfg.active ready (decode marked markedCfg) staged executed postCfg.active postCfg.init
  exact ⟨_, finishRetirement_of_tail postCfg.init pc frame cycles output counter cleared,
    (realize_capture target post.memory memory.symm).symm ▸ normal⟩

end SP1Clean.Semantics.SailSnapshot
