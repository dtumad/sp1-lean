module

public import SP1Clean.Proofs.Completeness.MixedBumpInventory
import SP1Clean.Proofs.Completeness.MixedInstructionBuckets

/-! # CPU State continuity at the cuts of a mixed execution

The ordinary and ECALL routes read the same complete replay. Its clock and program
counter determine both the outgoing normalized state and the next incoming state.
-/

public section

namespace SP1Clean.TraceGen
open Machine Semantics FormalModel.Shard

/-- The input-side State record on either kind of mixed instruction. -/
@[expose] def MixedCompiledRow.pulledState : MixedCompiledRow → StateRecord
  | .ordinary row => row.routed.pullState
  | .syscall _ _ call => StateRecord.canonical call.clock call.pc.toNat

/-- Encode the actual state at a complete replay cut with the public five-limb split. -/
@[expose] def StateRecord.ofExecutionState (s : ExecutionState) : StateRecord :=
  StateRecord.canonical s.clock ((s.sail.regs.get? LeanRV64D.Register.PC).getD 0).toNat

/-- The raw output, including any required StateBump normalization, reaches the same
complete state from which the next instruction consumes its canonical input. -/
theorem mixed_state_cut {limits : ResourceLimits} {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]
    {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (execution : AdmissibleExecution limits p image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy p image) image.program AccessFrontier.initial source.realize events = some rows)
    {cut : ℕ} {event : ExecutionEvent} (active : events[cut]? = some event) :
    ∃ row before next, rows[cut]? = some row ∧
      executionTrajectory (policy p image) image.program source.realize events cut = some before ∧
      executionTrajectory (policy p image) image.program source.realize events (cut+1) = some next ∧
      row.pulledState = StateRecord.ofExecutionState before ∧ row.bumpInput.raw.normalize = StateRecord.ofExecutionState next := by
  obtain ⟨before,incoming,next,prefixState,replay,entry⟩ := routeMixedRows?_at routed active
  change mixedAccessPrefix (policy p image) image.program source.realize events cut = some (before,incoming) at prefixState
  obtain ⟨other,otherFront,traj,same,_⟩ := admissibleExecution_mixedAccessPrefix execution cut
  obtain ⟨sameState,sameFront⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans prefixState))
  subst other otherFront
  have after : executionTrajectory (policy p image) image.program source.realize events (cut+1) = some next := by
    rw [executionTrajectory_succ _ _ _ _ active,traj,Option.bind_some,replay]
  cases event with
  | ordinary =>
    obtain ⟨view,r,projection,made,atRow⟩ := entry
    obtain ⟨obs,observed,_,_,_,_⟩ := admissibleExecution_routeObservations execution
    have nextPrefix : mixedAccessPrefix (policy p image) image.program source.realize events (cut+1) = some (next,r.nextFrontier) := by
      simp [mixedAccessPrefix_succ _ _ _ _ active,prefixState,mixedAccessStep,emitMixedAccessStep?,replay,projection,made]
    have rank := compiled_mem_at_rank observed active prefixState projection made nextPrefix
    obtain ⟨chosen,next',npc,chosenAt,nextAt,npcAt,_,out⟩ := admissibleExecution_ordinaryPushedState execution observed active
    obtain rfl := Option.some.inj (chosenAt.symm.trans rank)
    have sameNext := Option.some.inj (nextAt.symm.trans after)
    subst next'
    obtain ⟨clk,pc⟩ := compileInstructionEvent?_coordinates made
    refine ⟨.ordinary r,before,next,atRow,traj,after,?_,?_⟩
    · change StateRecord.canonical r.routed.clock r.routed.pc = _
      rw [clk,pc,StateRecord.ofExecutionState,(projectSP1Transition?_components projection).1]
      rfl
    · change r.routed.rawPushState.normalize = _
      rw [out,StateRecord.ofExecutionState,npcAt]
      rfl
  | syscall call =>
    obtain ⟨current,final,atCurrent,step⟩ := execution.1.2.step_at active
    have sameCurrent := Option.some.inj (atCurrent.symm.trans traj)
    subst current
    have sameFinal := Option.some.inj (step.replay.symm.trans replay)
    subst final
    refine ⟨.syscall incoming before.clock call,before,next,entry,traj,after,?_,?_⟩
    · cases step with
      | syscall success =>
        obtain ⟨pc,host,atPc,_,_,_,_,rfl⟩ := HostState.step_observations success
        change StateRecord.canonical before.clock pc.toNat = _
        rw [StateRecord.ofExecutionState,atPc]
        rfl
    · have out := (admissibleExecution_syscallPushedState execution active).2
      change (syscallPushedState call).normalize = _
      rw [out]
      cases step with
      | syscall success =>
        obtain ⟨pc,host,atPc,_,ran,_,targetEq,rfl⟩ := HostState.step_observations success
        have nextPc := (host.matchesStates ran atPc before.clock).2.2.2.2.1
        simp only [StateRecord.ofExecutionState,targetEq,nextPc,Option.getD_some]
        rfl

/-- Chronological instruction and normalization edges at a single tape position. -/
@[expose] def MixedCompiledRow.stateEdges (row : MixedCompiledRow) : List (StateRecord × StateRecord) :=
  (row.pulledState,row.bumpInput.raw) ::
    if row.bumpInput.raw = row.bumpInput.raw.normalize then [] else [(row.bumpInput.raw,row.bumpInput.raw.normalize)]

private theorem joined (rows : List MixedCompiledRow) (atCut : ℕ → StateRecord) (offset : ℕ)
    (edges : ∀ i r, rows[i]? = some r →
      r.pulledState = atCut (offset + i) ∧ r.bumpInput.raw.normalize = atCut (offset + (i+1))) :
    LookupAccessList.IsHandoffChain (atCut offset) (rows.flatMap MixedCompiledRow.stateEdges)
      (atCut (offset + rows.length)) := by
  induction rows generalizing offset with
  | nil => simp [LookupAccessList.IsHandoffChain]
  | cons r tail ih =>
    have first := edges 0 r (by simp)
    simp only [Nat.add_zero,Nat.zero_add] at first
    have rest := ih (offset+1) (fun i row h => by
      have e := edges (i+1) row (by simpa only [List.getElem?_cons_succ] using h)
      simpa only [Nat.add_assoc,Nat.add_comm 1 i,Nat.add_left_comm] using e)
    have same : offset + 1 + tail.length = offset + (r :: tail).length := by simp; omega
    rw [same] at rest
    rw [List.flatMap_cons]
    apply LookupAccessList.IsHandoffChain.append (middle := atCut (offset+1)) _ rest
    unfold MixedCompiledRow.stateEdges
    split <;> rename_i h
    · exact ⟨first.1,h.trans first.2⟩
    · exact ⟨first.1,rfl,first.2⟩

/-- The generated mixed tape describes one complete CPU State handoff from the source
clock and PC to the target clock and PC, with exactly the selected normalization links. -/
theorem mixed_state_chain {limits : ResourceLimits} {p : ℕ} [Fact p.Prime] [Fact (2^25 < p)]
    {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (execution : AdmissibleExecution limits p image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy p image) image.program AccessFrontier.initial source.realize events = some rows) :
    LookupAccessList.IsHandoffChain (StateRecord.canonical source.clock source.pc.toNat)
      (rows.flatMap MixedCompiledRow.stateEdges) (StateRecord.canonical target.clock target.pc.toNat) := by
  let trajectory := executionTrajectory (policy p image) image.program source.realize events
  let record := fun i => StateRecord.ofExecutionState ((trajectory i).getD source.realize)
  obtain ⟨_,same,length⟩ := admissibleExecution_routeMixedRows execution
  cases Option.some.inj (same.symm.trans routed)
  have chain := joined rows record 0 (fun i r h => by
    have inside := (List.getElem?_eq_some_iff.mp h).1
    rw [length] at inside
    obtain ⟨row,before,next,atRow,traj,nextAt,fromRow,toRow⟩ := mixed_state_cut execution routed (List.getElem?_eq_getElem inside)
    cases Option.some.inj (atRow.symm.trans h)
    simpa only [Nat.zero_add,record,trajectory,traj,nextAt,Option.getD_some] using And.intro fromRow toRow)
  have start : trajectory 0 = some source.realize := executionTrajectory_zero ..
  have stop : trajectory rows.length = some target.realize := by
    dsimp only [trajectory,executionTrajectory]
    rw [length,List.take_length]
    exact execution.1.2.replay
  have snapshot (s : ExecutionSnapshot) : StateRecord.ofExecutionState s.realize = StateRecord.canonical s.clock s.pc.toNat := rfl
  simpa only [Nat.zero_add,record,start,stop,Option.getD_some,snapshot] using chain

end SP1Clean.TraceGen
