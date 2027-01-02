module

public import SP1Clean.Export.NativeHintGrounding

/-! # Grounded prefix transitions of the represented native queue on the actual CPU -/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Clean.Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU HostHintReadLocal WriteSourceRegistry HostHintQueue WriteEffects WriteAllocation
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

/-- Earlier timed grounding transports the actual operand values back from the matched
Memory walk to the original CPU row, including its micro-time read windows. -/
theorem PrefixSteps.cpu_inputs {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {limit : ℕ}
    (previous : PrefixSteps c valid limit) (i : Fin c.ordered.length) (early : i.val < limit) :
    let facts := eventFacts (cpuBoundary w).data (cpuWords w) c.ordered[i.val]
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline facts.statePull ∧
      ∀ mp ∈ facts.memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
        LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value := by
  have bound : i.val < c.rows.length := c.aligned.length_eq ▸ (by simpa only [List.length_map] using i.isLt)
  have aligned := c.aligned.get bound (by simpa only [List.length_map] using i.isLt)
  simp only [List.get_eq_getElem,List.getElem_map] at aligned
  have grounded := (previous ⟨i.val,bound⟩ early).1
  exact ⟨localStateTruth_congr aligned.pullTime.symm aligned.pullPc.symm grounded.1,
    aligned.pullCurrency grounded.1 (fun mp m => ⟨(grounded.2 mp m).1.1,(grounded.2 mp m).1.2.1,(grounded.2 mp m).2⟩)⟩

/-- A successor on a nonempty dense trace extends the preceding paired state by precisely
the one row's replay, even when the segment begins at an intermediate local clock. -/
theorem paired_predecessor {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} (i : Fin c.ordered.length)
    {next : ExecutionState} (atNext : c.pairedTrajectory valid (i.val+1) = some next) :
    ∃ current, c.pairedTrajectory valid i.val = some current ∧
      replayStep? (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current c.ordered[i.val].event = some next := by
  change ExecutionCarrier.pairedTrajectory c _ _ _ _ = _ at atNext
  have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
  rw [ExecutionCarrier.pairedTrajectory_succ c _ _ _ member (c.time_of_ordered_at (List.getElem?_eq_getElem i.isLt))] at atNext
  exact Option.bind_eq_some_iff.mp atNext

/-- The represented queue at one dense replay cut in the final, immutable physical node store. -/
@[expose] def QueueStateAt (store : Store) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) (n : ℕ) (state : State SP1Field) : Prop :=
  ∀ current, c.pairedTrajectory valid n = some current → Represents store (Address.toNat state.head) current.host.io.hints

/-- At a guarded original HINT a represented incoming queue yields its represented successor
on the same paired CPU trajectory. HINT_READ pops precisely one node; HINT_LEN keeps it. -/
theorem QueueMatches.advance {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {limit : ℕ}
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {store : Store} (stored : PersistentQueue w store) (previous : PrefixSteps c valid limit)
    (i : Fin c.ordered.length) (early : i.val < limit) {row : SyscallInstrsChip.Inputs SP1Field} (atRow : c.ordered[i.val] = .syscall row)
    {q : HostQueueOrder.Row (p := SP1Prime)} (matched : QueueMatches w row q)
    (before : QueueStateAt store c valid i.val (HostQueueOrder.edge q).1) :
    QueueStateAt store c valid (i.val+1) (HostQueueOrder.edge q).2 := by
  intro next atNext
  obtain ⟨current,paired,_⟩ := paired_predecessor i atNext
  have inputs := previous.cpu_inputs i early
  simp only [atRow] at inputs
  have cut := native_syscall_replay (native_replay_inputs w checked fit raw) valid c i row atRow paired inputs.1
    (fun _ m => inputs.2 _ (List.mem_append_left _ m))
  rcases q with ⟨index,env⟩
  cases index with
  | none =>
    obtain ⟨bytes,rest,_,represented,ran,_⟩ := native_hint_read_run checked fit raw stored matched cut (before current paired)
    have out := (congrArg Word.toBitVec64 (congrArg HostCallChip.Message.result matched.2)).symm
    have after := (cut.step ran out).1
    obtain rfl := Option.some.inj (atNext.symm.trans after)
    exact represented
  | some empty =>
    have ran := native_hint_length_run checked fit raw stored matched cut (before current paired)
    have out := (congrArg Word.toBitVec64 (congrArg HostCallChip.Message.result matched.2)).symm
    have after := (cut.step ran out).1
    obtain rfl := Option.some.inj (atNext.symm.trans after)
    exact before current paired

/-- The physical hook ordinal and the reached CPU reply cursor select the same returned buffers. -/
theorem returned_hints_at_cursor {s : WriteStreams} {initial final : HostState} (endpoints : s.Binds initial final)
    {n : ℕ} {reply : HookReply} (found : s.hooks[n]? = some reply) {current : HostState}
    (remaining : current.replies = initial.replies.drop n) {request : HookRequest} {hints : List Bytes} {rest : List HookReply}
    (top : current.replies = ⟨request,hints⟩ :: rest) : reply.hints = hints := by
  have inSource : initial.replies[n]? = some reply := by
    rw [endpoints.replies,List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1,found]
  have same := congrArg (fun xs : List HookReply => xs[0]?) (remaining.symm.trans top)
  simp only [List.getElem?_drop,Nat.add_zero,inSource,List.getElem?_cons_zero,Option.some.injEq] at same
  exact congrArg HookReply.hints same

/-- A genuine allocator updates the represented head with exactly the bytes applied by the
same CPU WRITE. This covers direct, nonempty hook, and zero-buffer hook transitions. -/
theorem SailWrites.allocate {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store} (stored : PersistentQueue w store)
    (tape : ObservedWriteTape w store ds)
    (readInputs : ∀ d ∈ ds, RealizedWriteInput paths image source target store d) {limit : ℕ} (previous : PrefixSteps c valid limit)
    (i : Fin c.ordered.length) (early : i.val < limit) {o : Open SP1Field} (live : o ∈ (allocationInputs (observed w)).1)
    {d : Dispatch SP1Field} (md : d ∈ ds) (atCpu : DispatchAt c i d) (ticket : o.ticket = d.ticket d.flags)
    (before : QueueStateAt store c valid i.val o.previous) : QueueStateAt store c valid (i.val+1) o.outgoing := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp md
  let k : Fin ds.length := ⟨j,hj⟩
  let d := ds[k.val]
  have equal : i = position k := Fin.ext (c.timeline.strictMono_start.injective (atCpu.1.trans (writes.atCall k).1.symm))
  subst i
  have earlier : PrefixSteps c valid (position k).val := fun a h => previous a (lt_trans h early)
  have inputs := previous.cpu_inputs (position k) early
  obtain ⟨current,bytes,next,here,there,read,effect,_,_⟩ :=
    writes.cpu_step (native_replay_inputs w checked fit raw) k earlier inputs.1 inputs.2
  intro actual atNext
  obtain rfl := Option.some.inj (atNext.symm.trans there)
  have m : d ∈ ds := List.getElem_mem k.isLt
  obtain ⟨dv,_⟩ := physical_dispatch_valid w checked fit raw d (tape.exhaustive.mem_iff.mp m)
  have flags := dv.route_flags (tape.origin d m).1
  obtain ⟨x,mx,send⟩ := List.mem_map.mp ((native_allocation_tickets w checked fit raw).1.mem_iff.mpr (List.mem_map_of_mem (f := Open.ticket) live))
  have xMem := tape.exhaustive.mem_iff.mpr (allocating_dispatch_active w checked fit raw x mx)
  have stamp : Address.toNat x.request.header.clock = Address.toNat d.request.header.clock :=
    congrArg (fun t : QueueTicket SP1Field => Address.toNat t.clock) (send.trans ticket)
  obtain rfl := List.inj_on_of_nodup_map (tape.chronological.imp Nat.ne_of_lt) xMem m stamp
  have gates := (native_allocation_tickets w checked fit raw).2 d mx
  have prior := before current here
  cases route : d.route with
  | hint =>
    have direct : d.flags.direct = 1 := by rw [flags,route]; rfl
    obtain ⟨_,data,memory,_,bind,_⟩ := readInputs d m
    have sameBytes : data = bytes := Option.some.inj (memory.symm.trans read)
    obtain ⟨node,found,content⟩ := bind route
    rw [sameBytes] at content
    have rep := native_direct_prepend stored checked fit raw mx direct live ticket found prior
    change d.route.Effect current.host bytes actual.host at effect
    rw [route] at effect
    rw [effect,← content]
    exact rep
  | hook fd =>
    obtain ⟨reply,found,prepend⟩ := (tape.returned d m fd route).represents stored checked fit raw o live ticket
    obtain ⟨other,data,_,paired,remaining,_⟩ := writes.execute k earlier
    have sameHost : current = other := Option.some.inj (here.symm.trans paired)
    rw [← sameHost] at remaining
    change d.route.Effect current.host bytes actual.host at effect
    rw [route] at effect
    obtain ⟨added,rest,top,out⟩ := effect
    rw [out,← returned_hints_at_cursor tape.endpoints found remaining top]
    exact prepend _ prior
  | stdout | stderr | publicValues | ignored =>
    have invalid := gates.2
    rw [flags,route] at invalid
    simp [routeFlags,DispatchFlags.hook] at invalid

end SP1Clean.Export.WriteObservationAssembly
