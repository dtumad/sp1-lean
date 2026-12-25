module

public import SP1Clean.Export.NativeWriteCpuStep
import SP1Clean.Export.NativeCpuStepInputs
import SP1Clean.Export.NativeHostReadContracts

/-! # Closing the WRITE case of native CPU and Sail grounding -/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal WriteEffects WriteSourceRegistry
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Only real HINT_READ instructions can contain grouped host RAM word transfers.
Every occurrence, including one with the same value as a different instruction, is
attributed through the active guarded handler and its original physical CPU clock. -/
theorem native_nonread_words (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (event : ExecutionRow SP1Prime) (live : event ∈ LocalCore.executionRows (cpuCore w))
    (nonread : ∀ row, event = .syscall row → (syscallEventOfRow row).rawCode ≠ SyscallKind.hintRead.code) :
    wordsAt (cpuBoundary w).data (cpuWords w) event = [] := by
  let host := nativeHost w
  have h := native_replay_inputs w checked fit raw
  obtain ⟨store,stored⟩ := native_persistent_queue w checked fit raw
  have specs := native_host_queue_specs checked fit raw stored (handlerTable host) (List.mem_cons_self ..)
  have shared : (handlerTable host).data = (cpuBoundary w).data :=
    (host.same_data _ (handlerTable_mem host)).trans (HostHintQueueBoundary.projected_data (cpuBoundary w))
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro word found
  obtain ⟨handler,mh,env,_,call,atCpu⟩ := h.wordOwner live found
  obtain ⟨row,member,same⟩ := List.mem_map.mp (List.mem_filter.mp mh).1
  have guard := specs row member
  rw [Table.environment,shared,handlerTable_component,same] at guard
  exact nonread _ atCpu (read_call_code _ _ call (HostHintReadCoverage.active_spec _ guard (of_decide_eq_true (List.mem_filter.mp mh).2)))

/-- The physical syscall row and its original HINT word transfers supply the common timed grounding inputs. -/
theorem ReplayInputs.syscall_grounding (h : ReplayInputs w) (event : ExecutionRow SP1Prime) (row : SyscallInstrsChip.Inputs SP1Field)
    (live : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w)) (valid : image.Valid) :
    SyscallGroundingInputs (cpuBoundary w).data (cpuWords w) event row := by
  have active : row ∈ activeSystemRows (LocalCore.systemTable (cpuCore w) 3) (syscallInstrsRow (cpuCore w).data) (·.is_real) := by
    simpa [LocalCore.executionRows] using live
  obtain ⟨_,_,_,real⟩ := activeSystemRows_member _ _ _ active
  have program := h.syscall_program valid row live
  refine ⟨real,(syscall_operands_of_committed row _ program).1,native_syscall_contract h row live,?_⟩
  intro r found
  obtain ⟨access,time,_⟩ := h.word_touch event found
  exact ⟨access,time ▸ access.touch⟩

/-- At a genuine WRITE the raw packet, reconstructed RAM and host effects discharge
both the complete timed step and every location's frame in the grounding induction. -/
theorem SailWrites.engineFacts {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (k : Fin ds.length) (earlier : PrefixSteps c valid (position k).val) :
    let row := eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[(position k).val]
    LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline row ∧
      FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline row := by
  let i := position k
  let event := c.ordered[i.val]
  have h := native_replay_inputs w checked fit raw
  obtain ⟨_,row,ordered,code,_,_,_⟩ := writes.atCall k
  have member : event ∈ LocalCore.executionRows (cpuCore w) := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
  have eq : event = .syscall row := ordered
  have words := native_nonread_words checked fit raw event member (by
    intro a same
    have sameRow : a = row := ExecutionRow.syscall.inj (same.symm.trans eq)
    rw [sameRow]
    change Word.toBitVec64 (HostCallChip.message row).code ≠ SyscallKind.hintRead.code
    rw [code]
    decide)
  apply c.syscall_engineFacts_of_effects valid event member row eq (h.syscall_grounding event row (eq ▸ member) valid)
  intro pull currency
  obtain ⟨current,_,next,paired,successor,_,_,step,unchanged⟩ := writes.cpu_step h k earlier pull currency
  refine ⟨i.val,current,next,List.getElem?_eq_getElem i.isLt,paired,successor,step,?_,fun cell _ => unchanged cell⟩
  intro word present
  change word ∈ wordsAt (cpuBoundary w).data (cpuWords w) event at present
  rw [words] at present
  exact (List.not_mem_nil present).elim

/-- Ground the entire native segment by deriving only the other original CPU cases.
WRITE advances on its actual host and authentic guest memory. The walk establishes every
earlier premise internally, including at the first event and at the terminal endpoint. -/
theorem SailWrites.ground {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (other : ∀ i : Fin c.ordered.length,
      (∀ input, c.ordered[i.val] = .syscall input → (HostCallChip.message input).code.toBitVec64 ≠ SyscallKind.write.code) →
        PrefixSteps c valid i.val → let row := eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[i.val]
        LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline row ∧
          FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline row) :
    PrefixSteps c valid c.ordered.length ∧
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (finalBoundaryStateMessage (cpuBoundary w).publicInput) ∧
    ∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc (StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)) msg.value := by
  apply native_cpu_induction (native_replay_inputs w checked fit raw) c valid
  intro i earlier
  by_cases isWrite : ∃ row, c.ordered[i.val] = .syscall row ∧ (HostCallChip.message row).code.toBitVec64 = SyscallKind.write.code
  · obtain ⟨k,rfl,_⟩ := (writes.covers i).mp isWrite
    exact writes.engineFacts checked fit raw k earlier
  · exact other i (fun row eq code => isWrite ⟨row,eq,code⟩) earlier

end SP1Clean.Export.WriteObservationAssembly
