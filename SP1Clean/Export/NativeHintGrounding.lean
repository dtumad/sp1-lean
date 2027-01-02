module

public import SP1Clean.Export.NativeHintResources

/-! # Native HINT execution and timed grounding at the represented current queue -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal WriteSourceRegistry HostHintQueue WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- The original HINT_READ and both HINT_LEN selectors discharge the complete timed
step and RAM frame at their real CPU position when their head denotes the incoming queue. -/
theorem native_hint_engineFacts (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) (i : Fin c.ordered.length) {row : SyscallInstrsChip.Inputs SP1Field}
    (atRow : c.ordered[i.val] = .syscall row) (q : HostQueueOrder.Row (p := SP1Prime)) (matched : QueueMatches w row q)
    (head : ∀ current, c.pairedTrajectory valid i.val = some current →
      Represents store (Address.toNat (HostQueueOrder.edge q).1.head) current.host.io.hints) :
    let facts := eventFacts (cpuBoundary w).data (cpuWords w) (.syscall row)
    LocalStepFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts ∧
      FrameFact (image.toGuestProgram valid) (c.trajectory valid) source.sail.realize c.timeline facts := by
  have h := native_replay_inputs w checked fit raw
  have member := c.exhaustive.mem_iff.mp (atRow ▸ List.getElem_mem i.isLt)
  apply c.syscall_engineFacts_of_effects valid (.syscall row) member row rfl (h.syscall_grounding _ row member valid)
  intro pull currency
  have time := native_carrier_clock (w := w) c i
  rw [atRow] at time
  have incoming := pull
  obtain ⟨n,state,present,when_,_⟩ := pull
  have same := c.timeline.strictMono_start.injective (when_.symm.trans time)
  subst n
  obtain ⟨current, paired, _⟩ := Option.map_eq_some_iff.mp present
  have cut := native_syscall_replay h valid c i row atRow paired incoming (fun mp m => currency mp (List.mem_append_left _ m))
  rcases q with ⟨index,env⟩
  cases index with
  | none =>
    let input := HostHintReadCoverage.input env
    obtain ⟨bytes,rest,_,_,ran,inventory⟩ := native_hint_read_run checked fit raw stored matched cut (head current paired)
    have out : (HostHintReadChip.execution input current.host bytes rest).result = (HostCallChip.message row).result.toBitVec64 :=
      (congrArg Word.toBitVec64 (congrArg HostCallChip.Message.result matched.2)).symm
    obtain ⟨after,step⟩ := cut.step ran out
    rw [atRow] at step
    have effects := hint_memory_effect input current.host bytes rest (wordsAt (cpuBoundary w).data (cpuWords w) (.syscall row))
      (fun r m => (h.word_touch (.syscall row) m).1) inventory current.sail (StateMsg.pcBits (SyscallInstrsChip.statePulledMessage row))
    exact ⟨i.val,current,_,atRow ▸ List.getElem?_eq_getElem i.isLt,paired,after,step,effects⟩
  | some empty =>
    let input := valueFromOffset HostHintLengthChip.Inputs 0 env
    have ran := native_hint_length_run checked fit raw stored matched cut (head current paired)
    have out : (HostHintLengthChip.execution input current.host).result = (HostCallChip.message row).result.toBitVec64 :=
      (congrArg Word.toBitVec64 (congrArg HostCallChip.Message.result matched.2)).symm
    obtain ⟨after,step⟩ := cut.step ran out
    rw [atRow] at step
    have regs := (current.host.run_eq_some_iff ..).mp ran
    have actual : (HostCallChip.message row).code.toBitVec64 = SyscallKind.hintLength.code := by
      exact (Option.some.inj (cut.registers.1.symm.trans regs.2.1))
    have noWords := native_nonread_words checked fit raw (.syscall row) member (by
      intro other eq
      obtain rfl := ExecutionRow.syscall.inj eq
      change (HostCallChip.message row).code.toBitVec64 ≠ SyscallKind.hintRead.code
      rw [actual]
      decide)
    refine ⟨i.val,current,_,atRow ▸ List.getElem?_eq_getElem i.isLt,paired,after,step,?_,fun _ _ => rfl⟩
    intro word inside
    change word ∈ wordsAt (cpuBoundary w).data (cpuWords w) (.syscall row) at inside
    exact (List.not_mem_nil (noWords ▸ inside)).elim

/-- The entire CPU grounding now follows from agreement of the physical and semantic
head at matched hint positions. All eight handlers execute internally from that agreement. -/
theorem SailWrites.ground_of_queue_heads {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store} (stored : PersistentQueue w store)
    (heads : ∀ (i : Fin c.ordered.length) (row : SyscallInstrsChip.Inputs SP1Field), c.ordered[i.val] = .syscall row →
      ∀ q, QueueMatches w row q → PrefixSteps c valid i.val → ∀ current, c.pairedTrajectory valid i.val = some current →
        Represents store (Address.toNat (HostQueueOrder.edge q).1.head) current.host.io.hints) :
    PrefixSteps c valid c.ordered.length ∧
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (finalBoundaryStateMessage (cpuBoundary w).publicInput) ∧
    ∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc (StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)) msg.value := by
  apply writes.ground_of_hint_rows checked fit raw
  intro i row atRow q matched earlier
  exact native_hint_engineFacts valid c checked fit raw stored i atRow q matched (heads i row atRow q matched earlier)

end SP1Clean.Export.WriteObservationAssembly
