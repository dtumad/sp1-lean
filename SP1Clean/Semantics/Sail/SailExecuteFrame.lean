module

public import SP1Clean.Semantics.Sail.RetirementRegisters
public import SP1Clean.Semantics.Sail.SailRetirement

/-! # Circuit-independent execute and retirement frames

Shared configuration frames and the official retirement composition. The inversion theorem
recovers an actual normally retiring execute stage without assuming total success of that stage.
Instruction families discharge its direct-execution and preservation obligations.
-/

@[expose] public section

open Clean

namespace SP1Clean.Advance
open SP1Clean Sail Sail.ArchSem LeanRV64D LeanRV64D LeanRV64D.Functions
open SP1Clean.Semantics SP1Clean.TryStepReduction

/-- Initialization supplies an actual value for every architectural GPR, including x0. -/
theorem initialized_gpr (source : SailState) (initialized : source.isInitialized) (index : BitVec 5) :
    ∃ value, source.get_reg? index = some value := by
  unfold SailState.get_reg?
  split_ifs
  · exact ⟨_, rfl⟩
  · refine ⟨cast (reg_idx_must_64 index) (source.regs.get _ (initialized _)), ?_⟩
    rw [Std.ExtDHashMap.get?_eq_some_get (initialized _)]
    simp only [eqRec_eq_cast]
    apply cast_eq_iff_heq.mpr
    congr 1
    · exact reg_idx_must_64 index
    · exact (cast_heq _ _).symm

/-- Staging the sequential successor does not change the platform configuration. -/
theorem SailConfigured.writeNextPC {source : SailState} (configured : SailConfigured source)
    (pc : BitVec 64) : SailConfigured { source with regs := source.regs.insert Register.nextPC pc } := by
  apply SailConfigured.congr configured (source.isInitialized_insert configured.init _ _)
  rintro register (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    rw [Std.ExtDHashMap.get?_insert, dite_eq_right (by decide)]

/-- Arithmetic or load writeback preserves every retirement-control register; this includes
discarded GPR writes to x0. -/
theorem writeGPR_frame (state : SailState) (rd : BitVec 5) (value : BitVec 64) :
    Semantics.DestinationFrame (some rd) state
      (if rd = 0#5 then state else {state with regs := (state.regs.insert (reg_idx_to_Register rd)
        (bitVecToRegidxVal rd value))}) := by
  split_ifs with zero
  · exact .refl _
  · refine ⟨fun reg fixed => ?_, rfl, rfl⟩
    rw [Std.ExtDHashMap.get?_insert, dite_eq_right]
    simpa only [beq_iff_eq] using Ne.symm (fixed.2 rd rfl zero)

/-- Staging a jump destination writes only nextPC. -/
theorem writeNextPC_frame (state : SailState) (pc : BitVec 64) :
    Semantics.DestinationFrame none state {state with regs := state.regs.insert .nextPC pc} := by
  refine ⟨fun reg fixed => ?_, rfl, rfl⟩
  rw [Std.ExtDHashMap.get?_insert, dite_eq_right]
  simpa only [beq_iff_eq] using Ne.symm fixed.1

/-- A GPR write, or a discarded x0 write, preserves the platform configuration. -/
theorem SailConfigured.writeGPR {source : SailState} (configured : SailConfigured source)
    (rd : BitVec 5) (value : BitVec 64) :
    SailConfigured (if rd = 0 then source else
      { source with regs := source.regs.insert (reg_idx_to_Register rd) (bitVecToRegidxVal rd value) }) := by
  split_ifs
  · exact configured
  · apply SailConfigured.congr configured (source.isInitialized_insert configured.init _ _)
    rintro register (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [Std.ExtDHashMap.get?_insert, dite_eq_right (by unfold reg_idx_to_Register; split <;> decide)]

/-- A GPR write (including x0) preserves the staged architectural successor. -/
theorem writeGPR_nextPC (state : SailState) (rd : BitVec 5) (value : BitVec 64) :
    (if rd = 0#5 then state else {state with regs := (state.regs.insert (reg_idx_to_Register rd)
      (bitVecToRegidxVal rd value))}).regs.get? Register.nextPC = state.regs.get? Register.nextPC := by
  split_ifs
  · rfl
  · rw [Std.ExtDHashMap.get?_insert, dite_eq_right (by unfold reg_idx_to_Register; split <;> decide)]

/-- Official retirement commits the staged successor and preserves the execute stage's GPRs,
memory and Sail output. The execute stage observes the actual source of each of these fields. -/
theorem retire_of_observed_execute {program : GuestProgram} {source : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (postcondition : SailState → Prop)
    (executeFrame : ∀ state, SailConfigured state →
      (∀ index, state.get_reg? index = source.get_reg? index) → state.mem = source.mem →
      state.sailOutput = source.sailOutput → state.regs.get? Register.PC = some pc →
      state.regs.get? Register.nextPC = some (pc + 4#64) → ∃ next,
      (runSail (execute decoded)) state = .ok (.Retire_Success ()) next ∧
        SailConfigured next ∧ postcondition next) :
    ∃ target post, SailRetiresNormally source target ∧ SailConfigured target ∧ postcondition post ∧
      target.regs.get? Register.PC = post.regs.get? Register.nextPC ∧
      (∀ index, target.get_reg? index = post.get_reg? index) ∧
      target.mem = post.mem ∧ target.sailOutput = post.sailOutput := by
  let pending := refreshedMip source
  have refresh := run_update_mip source configured.init
  let prepared : SailState := {source with regs := source.regs.insert Register.mip pending}
  have preparedCfg : SailConfigured prepared := SailConfigured.writeMip configured pending
  have preparedPc : prepared.regs.get? Register.PC = some pc := by
    simpa only [prepared, Std.ExtDHashMap.get?_insert,
      show (Register.mip == Register.PC) = false from rfl, Bool.false_eq_true, ↓reduceDIte] using atPc
  obtain ⟨increment, incrementRun⟩ : ∃ increment,
      (runSail (should_inc_minstret Privilege.Machine)) prepared = .ok increment prepared :=
    ⟨_, run_should_inc_minstret prepared preparedCfg.init _⟩
  let marked : SailState := {prepared with regs := prepared.regs.insert Register.minstret_increment increment}
  have markedCfg : SailConfigured marked := SailConfigured.writeMinstret preparedCfg increment
  have ready : StraightLineReady marked word := by
    simpa only [word_reassemble] using SailConfigured.toStraightLineReady preparedCfg increment pc _ _ _ _
      (fetchReady_of_romLoaded program prepared pc word loaded fetched preparedPc)
  let nextPc := BitVec.addInt (marked.regs.get Register.PC (ready.init _)) 4
  let staged : SailState := {marked with regs := marked.regs.insert Register.nextPC nextPc}
  have stagedCfg : SailConfigured staged := SailConfigured.writeNextPC markedCfg _
  have markedPc : marked.regs.get? Register.PC = some pc := by
    simpa only [marked, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte] using preparedPc
  have pcValue : marked.regs.get Register.PC (ready.init _) = pc := by
    rwa [Std.ExtDHashMap.get?_eq_some_get (ready.init _), Option.some.injEq] at markedPc
  have observed : ∀ index, staged.get_reg? index = source.get_reg? index := by
    intro index
    exact (SailState.get_reg?_insert_of_ne (s := marked)
      (by unfold reg_idx_to_Register; split <;> decide)).trans
      ((SailState.get_reg?_insert_of_ne (s := prepared)
        (by unfold reg_idx_to_Register; split <;> decide)).trans
        (SailState.get_reg?_insert_of_ne (s := source) (reg := Register.mip)
          (by unfold reg_idx_to_Register; split <;> decide)))
  have stagedPc : staged.regs.get? Register.PC = some pc := by
    simpa only [staged, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte] using markedPc
  have stagedNext : staged.regs.get? Register.nextPC = some (pc + 4#64) := by
    simp only [staged, Std.ExtDHashMap.get?_insert_self, nextPc, pcValue]
    rfl
  obtain ⟨post, executed, postCfg, holds⟩ := executeFrame staged stagedCfg observed rfl rfl stagedPc stagedNext
  obtain ⟨actual, _, normal, committed, gprs, sameMemory, registerFrame, initialized, _, output, _⟩ :=
    sailStep_of_ladder_bookkeeping source prepared staged post word decoded increment refresh incrementRun
      (by rw [Sail.run_readReg, preparedCfg.priv]) markedCfg.active ready (decode marked markedCfg)
      (by rw [Sail.run_writeReg]) executed postCfg.active postCfg.init
  refine ⟨actual, post, normal, ?_, holds, committed, gprs, sameMemory, output⟩
  apply SailConfigured.congr postCfg initialized
  rintro register (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact registerFrame _ (by decide) (by decide) (by decide)

/-- Compose an execute stage observing the actual incoming registers, memory and staged successor
with official retirement, retaining an arbitrary predicate on its resulting memory. -/
theorem retire_memory_of_observed_execute {program : GuestProgram} {source : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (memoryProperty : Std.ExtHashMap ℕ (BitVec 8) → Prop)
    (executeFrame : ∀ state, SailConfigured state →
      (∀ index, state.get_reg? index = source.get_reg? index) → state.mem = source.mem →
      state.regs.get? Register.PC = some pc →
      state.regs.get? Register.nextPC = some (pc + 4#64) → ∃ next,
      (runSail (execute decoded)) state = .ok (.Retire_Success ()) next ∧
        SailConfigured next ∧ memoryProperty next.mem) :
    ∃ target, SailRetiresNormally source target ∧ SailConfigured target ∧ memoryProperty target.mem := by
  obtain ⟨target, post, normal, cfg, property, _, _, memory, _⟩ :=
    retire_of_observed_execute configured loaded atPc fetched decode (fun post => memoryProperty post.mem)
      (fun state cfg regs mem _ => executeFrame state cfg regs mem)
  exact ⟨target, normal, cfg, memory ▸ property⟩

/-- A state-preserving execute stage composes with official retirement and its full memory frame. -/
theorem retire_frame_of_observed_execute {program : GuestProgram} {source : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (executeFrame : ∀ state, SailConfigured state →
      (∀ index, state.get_reg? index = source.get_reg? index) →
      state.regs.get? Register.PC = some pc →
      state.regs.get? Register.nextPC = some (pc + 4#64) → ∃ next,
      (runSail (execute decoded)) state = .ok (.Retire_Success ()) next ∧
        SailConfigured next ∧ next.mem = state.mem) :
    ∃ target, SailRetiresNormally source target ∧ SailConfigured target ∧ target.mem = source.mem := by
  apply retire_memory_of_observed_execute configured loaded atPc fetched decode
    (fun memory => memory = source.mem)
  intro state cfg observed sameMemory current successor
  obtain ⟨next, ran, nextCfg, preserved⟩ := executeFrame state cfg observed current successor
  exact ⟨next, ran, nextCfg, preserved.trans sameMemory⟩

/-- A total execute-stage frame is a special case of the observed-state retirement composition. -/
theorem retire_frame_of_execute {program : GuestProgram} {source : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (executeFrame : ∀ state, SailConfigured state → ∃ next,
      (runSail (execute decoded)) state = .ok (.Retire_Success ()) next ∧
        SailConfigured next ∧ next.mem = state.mem) :
    ∃ target, SailRetiresNormally source target ∧ SailConfigured target ∧ target.mem = source.mem :=
  retire_frame_of_observed_execute configured loaded atPc fetched decode
    (fun state cfg _ _ _ => executeFrame state cfg)

/-- A successful sequential Sail action exposes its actual intermediate state and return value. -/
theorem run_bind_success {α β : Type} (action : SailM α) (next : α → SailM β)
    (source target : SailState) (value : β)
    (ran : (runSail (action >>= next)) source = .ok value target) :
    ∃ middle result, (runSail action) source = .ok result middle ∧
      (runSail (next result)) middle = .ok value target := by
  cases h : (runSail action) source with
  | error error state =>
    simp only [runSail_bind, h] at ran
    cases ran
  | ok result middle =>
    exact ⟨middle, result, rfl, by rwa [run_bind_of_run' source middle action result h] at ran⟩

/-- Recover the execute stage of an actual ordinary retirement. The staged PC, sequential
successor and GPR reads come from the authenticated incoming state. The official retirement tail
commits the successful execute stage’s nextPC to both outgoing PC registers. -/
theorem normal_observed_direct_execute {program : GuestProgram} {source target : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (memoryProperty : Std.ExtHashMap ℕ (BitVec 8) → Prop)
    (pcProperty : Option (BitVec 64) → Prop)
    (frame : ∀ state, SailConfigured state →
      (∀ index, state.get_reg? index = source.get_reg? index) → state.mem = source.mem →
      state.regs.get? Register.PC = some pc → state.regs.get? Register.nextPC = some (pc + 4#64) → ∀ result next,
      (runSail (execute decoded)) state = .ok result next →
        (∀ other, result ≠ .ExecuteAs other) ∧ SailConfigured next ∧ memoryProperty next.mem ∧
          (result = .Retire_Success () → pcProperty (next.regs.get? Register.nextPC)))
    (normal : SailRetiresNormally source target) :
    SailConfigured target ∧ memoryProperty target.mem ∧
      target.regs.get? Register.nextPC = target.regs.get? Register.PC ∧ pcProperty (target.regs.get? Register.PC) ∧
      ((∀ state, SailConfigured state → (∀ index, state.get_reg? index = source.get_reg? index) → ∀ next,
        (runSail (execute decoded)) state = .ok (.Retire_Success ()) next →
          Semantics.ExecuteFrame state next) → Semantics.OrdinaryBookkeeping source target ∧
            Semantics.ExecutionFrame source target) ∧
      (∀ index : BitVec 5, (∀ state, SailConfigured state → (∀ i, state.get_reg? i = source.get_reg? i) → ∀ next,
        (runSail (execute decoded)) state = .ok (.Retire_Success ()) next →
          next.get_reg? index = state.get_reg? index) → target.get_reg? index = source.get_reg? index) := by
  obtain ⟨intermediate, preparedRun, increment, bits, post, incrementRun, hartRun, targetRun⟩ := normal
  let pending := refreshedMip source
  have refresh := run_update_mip source configured.init
  rw [refresh] at preparedRun
  cases preparedRun
  let prepared : SailState := {source with regs := source.regs.insert Register.mip pending}
  have preparedCfg : SailConfigured prepared := SailConfigured.writeMip configured pending
  have preparedPc : prepared.regs.get? Register.PC = some pc := by
    simpa only [prepared, Std.ExtDHashMap.get?_insert,
      show (Register.mip == Register.PC) = false from rfl, Bool.false_eq_true, ↓reduceDIte] using atPc
  let marked : SailState := {prepared with regs := prepared.regs.insert Register.minstret_increment increment}
  have markedCfg : SailConfigured marked := SailConfigured.writeMinstret preparedCfg increment
  have ready : StraightLineReady marked word := by
    simpa only [word_reassemble] using SailConfigured.toStraightLineReady preparedCfg increment pc _ _ _ _
      (fetchReady_of_romLoaded program prepared pc word loaded fetched preparedPc)
  let nextPc := BitVec.addInt (marked.regs.get Register.PC (ready.init _)) 4
  let staged : SailState := {marked with regs := marked.regs.insert Register.nextPC nextPc}
  have stagedCfg : SailConfigured staged := SailConfigured.writeNextPC markedCfg _
  have markedPc : marked.regs.get? Register.PC = some pc := by
    simpa only [marked, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte] using preparedPc
  have pcValue : marked.regs.get Register.PC (ready.init _) = pc := by
    rwa [Std.ExtDHashMap.get?_eq_some_get (ready.init _), Option.some.injEq] at markedPc
  have stagedPc : staged.regs.get? Register.PC = some pc := by
    simpa only [staged, Std.ExtDHashMap.get?_insert, beq_iff_eq, reduceCtorEq, ↓reduceDIte] using markedPc
  have stagedNext : staged.regs.get? Register.nextPC = some (pc + 4#64) := by
    simp only [staged, Std.ExtDHashMap.get?_insert_self, nextPc, pcValue]
    rfl
  have reduced := hartRun
  rw [run_hart_active_eq_of_ready marked word decoded 0 ready (decode marked markedCfg),
    run_bind_of_run marked _ _ (Sail.run_readReg_of_isInitialized marked Register.PC ready.init),
    run_writeReg_bind] at reduced
  obtain ⟨afterExecute, result, executeRun, rest⟩ := run_bind_success _ _ staged post _ reduced
  have observed : ∀ index, staged.get_reg? index = source.get_reg? index := by
    intro index
    exact (SailState.get_reg?_insert_of_ne (s := marked)
      (by unfold reg_idx_to_Register; split <;> decide)).trans
      ((SailState.get_reg?_insert_of_ne (s := prepared)
        (by unfold reg_idx_to_Register; split <;> decide)).trans
        (SailState.get_reg?_insert_of_ne (s := source) (reg := Register.mip)
          (by unfold reg_idx_to_Register; split <;> decide)))
  obtain ⟨direct, afterCfg, memory, successor⟩ := frame staged stagedCfg observed rfl stagedPc stagedNext result afterExecute executeRun
  have returned : result = .Retire_Success () ∧ afterExecute = post := by
    cases result
    case ExecuteAs other => exact False.elim (direct other rfl)
    all_goals
      simp only [pure_bind, runSail_pure] at rest
      cases rest
    all_goals exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := returned
  obtain ⟨actual, tailRun, pcTail, gprs, memoryTail, registers, initialized, cycles, output, counter, cleared⟩ := tail_bookkeeping _ afterCfg.init
  rw [tryStep_eq_of_hart_active source prepared 0 increment bits afterExecute refresh markedCfg.active incrementRun
    (by rw [Sail.run_readReg, preparedCfg.priv]) hartRun afterCfg.active, tailRun] at targetRun
  cases targetRun
  refine ⟨?_, by rwa [memoryTail], (registers _ (by decide) (by decide) (by decide)).trans pcTail.symm, ?_, ?_, ?_⟩
  · apply SailConfigured.congr afterCfg initialized
    rintro register (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact registers _ (by decide) (by decide) (by decide)
  · rw [pcTail]
    exact successor rfl
  · intro keep
    have held := keep staged stagedCfg observed afterExecute executeRun
    have decision := Semantics.retirementEnabled_of_run incrementRun
    have same : Semantics.retirementEnabled source = increment := by
      simpa only [Semantics.retirementEnabled, Std.ExtDHashMap.get?_insert,
        beq_iff_eq, reduceCtorEq, ↓reduceDIte] using decision
    refine ⟨Semantics.OrdinaryBookkeeping.of_tail same held.retirementRegisters afterCfg.init registers counter cleared,
      fun reg frozen => ?_, cycles.trans held.cycles, output.trans held.output⟩
    simp only [Semantics.SailSnapshot.executionRegister, decide_eq_false_iff_not, not_or,
      not_exists, not_and] at frozen
    obtain ⟨pc, npc, retired, inc, mip, event, gprs⟩ := frozen
    rw [registers reg pc retired event, held.registers reg ⟨npc, gprs⟩]
    simp only [staged, marked, prepared, Std.ExtDHashMap.get?_insert, beq_iff_eq,
      Ne.symm npc, Ne.symm inc, Ne.symm mip, ↓reduceDIte]

  · intro index preserved
    exact (gprs index).trans ((preserved staged stagedCfg observed afterExecute executeRun).trans (observed index))

/-- Recover actual incoming GPR observations and a direct execute result, then transport an
arbitrary memory predicate through official normal-retirement bookkeeping. -/
theorem normal_memory_of_observed_direct_execute {program : GuestProgram} {source target : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (memoryProperty : Std.ExtHashMap ℕ (BitVec 8) → Prop)
    (frame : ∀ state, SailConfigured state →
      (∀ index, state.get_reg? index = source.get_reg? index) → state.mem = source.mem → ∀ result next,
      (runSail (execute decoded)) state = .ok result next →
        (∀ other, result ≠ .ExecuteAs other) ∧ SailConfigured next ∧ memoryProperty next.mem)
    (normal : SailRetiresNormally source target) :
    SailConfigured target ∧ memoryProperty target.mem := by
  obtain ⟨cfg, memory, _⟩ := normal_observed_direct_execute configured loaded atPc fetched decode memoryProperty
    (fun _ => True) (fun state cfg registers memory _ _ result next executed => by
      obtain ⟨direct, afterCfg, preserved⟩ := frame state cfg registers memory result next executed
      exact ⟨direct, afterCfg, preserved, fun _ => trivial⟩) normal
  exact ⟨cfg, memory⟩

/-- A complete-memory frame is a special case of observed-state normal retirement. -/
theorem normal_frame_of_direct_execute {program : GuestProgram} {source target : SailState}
    {pc : BitVec 64} {word : BitVec 32} {decoded : instruction}
    (configured : SailConfigured source) (loaded : RomLoaded program source)
    (atPc : source.regs.get? Register.PC = some pc)
    (fetched : program.fetchWord pc = some word) (decode : ConfiguredDecode word decoded)
    (frame : ∀ state, SailConfigured state → ∀ result next,
      (runSail (execute decoded)) state = .ok result next →
        (∀ other, result ≠ .ExecuteAs other) ∧ SailConfigured next ∧ next.mem = state.mem)
    (normal : SailRetiresNormally source target) :
    SailConfigured target ∧ target.mem = source.mem := by
  apply normal_memory_of_observed_direct_execute configured loaded atPc fetched decode
    (fun memory => memory = source.mem) ?_ normal
  intro state cfg _ sameMemory result next ran
  obtain ⟨direct, nextCfg, preserved⟩ := frame state cfg result next ran
  exact ⟨direct, nextCfg, preserved.trans sameMemory⟩

end SP1Clean.Advance
