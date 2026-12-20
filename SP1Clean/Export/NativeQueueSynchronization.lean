module

public import SP1Clean.Export.NativeQueueGaps
import SP1ToMathlib.MultisetWalk.Synchronization

/-! # The actual pending hint queue at every matched CPU cut and the terminal seal -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal WriteSourceRegistry HostHintQueue WriteEffects WriteAllocation
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Synchronizing the complete queue walk with the reached CPU prefix authenticates its
current head at every physical HINT and its outgoing list when the whole segment is reached. -/
theorem SailWrites.queue_at_cuts {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store}
    (stored : PersistentQueue w store) (tape : ObservedWriteTape w store ds)
    (readInputs : ∀ d ∈ ds, RealizedWriteInput paths image source target store d)
    (limit : ℕ) (within : limit ≤ c.ordered.length) (previous : PrefixSteps c valid limit) :
    (∀ (i : Fin c.ordered.length), i.val ≤ limit → ∀ (row : SyscallInstrsChip.Inputs SP1Field), c.ordered[i.val] = .syscall row →
      ∀ q, QueueMatches w row q → QueueStateAt store c valid i.val (HostQueueOrder.edge q).1) ∧
      (limit = c.ordered.length → QueueStateAt store c valid limit (finalQueue (observed w))) ∧
      ∀ cut ≤ limit, ∃ state, QueueStateAt store c valid cut state := by
  obtain ⟨ops,pos,allOps,walk,inc,placed⟩ := tape.queue_positions c checked fit raw
  let stamp := fun op : QueueOperation => c.timeline.stepOf (HostQueueOrder.time (queueEdge op).2)
  have atStart (n : Nat) : c.timeline.stepOf (c.timeline.start n) = n :=
    c.timeline.stepOf_eq le_rfl (c.timeline.start_lt_of_lt (Nat.lt_succ_self _))
  have rank (j : Fin ops.length) : stamp ops[j.val] = (pos j).val := by
    change c.timeline.stepOf _ = _
    rw [← (placed j).1.1,atStart]
  have chronological : ops.Pairwise (fun a b => stamp a < stamp b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj early
    rw [rank ⟨i,hi⟩,rank ⟨j,hj⟩]
    exact inc (show (⟨i,hi⟩ : Fin ops.length) < ⟨j,hj⟩ from early)
  have start : QueueStateAt store c valid 0 (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) := by
    intro current atZero
    change some source.realize = some current at atZero
    obtain rfl := Option.some.inj atZero
    exact (SP1Clean.HostHintQueueBoundary.initial_binds (p := SP1Prime) source.host.io.hints
      (native_initial_frontier w fit raw).1).2.2.2.extend stored.extension
  have step (op) (m : op ∈ ops) (early : stamp op < limit) (prior : QueueStateAt store c valid (stamp op) (queueEdge op).1) :
      QueueStateAt store c valid (stamp op+1) (queueEdge op).2 := by
    obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp m
    let k : Fin ops.length := ⟨n,hn⟩
    have where_ := (placed k).1
    have atIndex := rank k
    change QueueAt c ds (pos k) ops[n] at where_
    change stamp ops[n] = (pos k).val at atIndex
    rw [eq] at atIndex where_
    rw [atIndex] at early prior ⊢
    cases op with
    | inl q =>
      obtain ⟨row,atRow,matched⟩ := where_.2
      exact matched.advance checked fit raw stored previous (pos k) early atRow prior
    | inr o =>
      obtain ⟨d,md,atCpu,ticket⟩ := where_.2
      have belongs := List.mem_append.mp (allOps.mem_iff.mp m)
      have live : o ∈ (allocationInputs (observed w)).1 := by simpa using belongs
      exact writes.allocate checked fit raw stored tape readInputs previous (pos k) early live md atCpu ticket prior
  have stay (n : Nat) (early : n < limit) (missing : ∀ op ∈ ops, stamp op ≠ n) :=
    writes.queue_gap checked fit raw tape previous ⟨n,lt_of_lt_of_le early within⟩ early (by
      intro op m same
      apply missing op (allOps.mem_iff.mpr m)
      change c.timeline.stepOf _ = _
      rw [same,atStart])
  have result := Multiset.Walk.synchronize queueEdge stamp ops walk chronological limit (QueueStateAt store c valid) start step stay
  refine ⟨?_,?_,result.2.2⟩
  · intro i before row atRow q matched
    have m : Sum.inl q ∈ ops := allOps.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inl) matched.1))
    have eq : stamp (.inl q) = i.val := by
      change c.timeline.stepOf (HostQueueOrder.time (HostQueueOrder.edge q).2) = _
      rw [← matched.time atRow,atStart]
    exact eq ▸ result.1 _ m (eq ▸ before)
  · intro endAt
    apply result.2.1
    intro op m
    obtain ⟨n,hn,eq⟩ := List.mem_iff_getElem.mp m
    have k := rank ⟨n,hn⟩
    rw [eq] at k
    rw [endAt,k]
    exact (pos ⟨n,hn⟩).isLt

/-- All mixed physical CPU rows, including all eight host calls, ground on the actual
paired Sail/host replay. The same final State/Memory frontier and the full outgoing
queue are derived from raw native acceptance, including on empty local segments. -/
theorem SailWrites.grounded {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store}
    (stored : PersistentQueue w store) (tape : ObservedWriteTape w store ds)
    (readInputs : ∀ d ∈ ds, RealizedWriteInput paths image source target store d) :
    PrefixSteps c valid c.ordered.length ∧
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (finalBoundaryStateMessage (cpuBoundary w).publicInput) ∧
    (∀ loc msg, LocalCore.memoryFinalFrontier (cpuCore w) loc = some msg →
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline loc (StateMsg.timeNat (finalBoundaryStateMessage (cpuBoundary w).publicInput)) msg.value) ∧
    (∀ final, c.pairedTrajectory valid c.ordered.length = some final → final.host.io.hints = target.host.io.hints) := by
  obtain ⟨allDone,state,frontier⟩ := writes.ground_of_queue_heads checked fit raw stored (by
    intro i row atRow q matched earlier
    exact (writes.queue_at_cuts checked fit raw stored tape readInputs i.val i.isLt.le earlier).1 i le_rfl row atRow q matched)
  refine ⟨allDone,state,frontier,?_⟩
  intro last reached
  have atEnd := (writes.queue_at_cuts checked fit raw stored tape readInputs _ le_rfl allDone).2.1 rfl last reached
  exact atEnd.unique stored.outgoing

end SP1Clean.Export.WriteObservationAssembly
