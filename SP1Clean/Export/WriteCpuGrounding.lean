import SP1Clean.Export.WriteCpuMemory

/-! # One exhaustive CPU and Memory carrier for the eight-handler native verifier -/

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness NativeCore TimedGrounding WriteSourceRegistry HostHintReadCPU
private abbrev F := ZMod SP1Prime
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State F}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory
  OrderedMemoryEnsemble.Inventory.views LocalCore.tables HostLocalCore.tables
variable {w : EnsembleWitness (assembly image source target final)}

private theorem ReplayInputs.boundaryChecked (h : ReplayInputs w) : (cpuBoundary w).Constraints :=
  HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ h.checked)

/-- Every execution-core table retains its checked constraints through the physical projections. -/
theorem ReplayInputs.coreChecked (h : ReplayInputs w) : (cpuCore w).Constraints :=
  HostLocalCore.localWitness_constraints _ (HostHintQueueBoundary.projected_constraints _ h.boundaryChecked)

private theorem ReplayInputs.valid (h : ReplayInputs w) : image.Valid :=
  (LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte).2.1.1.1

private theorem ReplayInputs.fetch (h : ReplayInputs w) : (cpuCore w).BalancedChannel programChannel.toRaw := by
  change BalancedInteractions ((cpuCore w).interactionsWith programChannel.toRaw)
  exact Eq.mpr (congrArg BalancedInteractions (core_program_ledger (supervisor (observed w)))) h.program

private theorem ReplayInputs.bounds (h : ReplayInputs w) (loc : MemLoc) :
    ∀ msg ∈ Multiset.filter (fun m => MemoryMsg.locOf m = loc)
        (↑(FinalMemoryEnsemble.records (LocalCore.finalWitness (cpuCore w))) : Multiset _) +
      pullsAt (sourceExecutionRows (cpuBoundary w)) loc + Multiset.filter (fun m => MemoryMsg.locOf m = loc)
        (↑((LocalCore.memoryRefreshes (cpuCore w)).map Prod.fst) : Multiset _), MemoryClockBounds msg := by
  let slot := packetSlot image source target final
  exact consumed_clock_bounds h.valid _ h.checked (slot.table (observed w)) (slot.table_component _) h.packet
    h.calls h.cursor h.words h.bytes h.cpu h.memory h.program
    (fun ch m => h.boundaries ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))) loc

private theorem prior_in_bounds (rows : List (RowFacts SP1Prime)) {r : RowFacts SP1Prime} (row : r ∈ rows)
    {p : MemoryMsg F × Nat} (inside : p ∈ r.memPulls) : p.1 ∈ pullsAt rows (MemoryMsg.locOf p.1) :=
  mem_pullsAt.mpr ⟨⟨r,row,p,inside,rfl⟩,rfl⟩

private theorem middle {α : Type*} (left : Multiset α) {xs : Multiset α} (right : Multiset α) {x : α}
    (found : x ∈ xs) : x ∈ left + xs + right :=
  Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr found)))

private theorem ReplayInputs.prior (h : ReplayInputs w) {r : RowFacts SP1Prime} (row : r ∈ sourceExecutionRows (cpuBoundary w))
    {p : MemoryMsg F × Nat} (inside : p ∈ r.memPulls) : MemoryClockBounds p.1 := by
  let loc := MemoryMsg.locOf p.1
  let finals := Multiset.filter (fun (m : MemoryMsg F) => MemoryMsg.locOf m = loc)
    (↑(FinalMemoryEnsemble.records (LocalCore.finalWitness (cpuCore w))) : Multiset _)
  let refresh := Multiset.filter (fun (m : MemoryMsg F) => MemoryMsg.locOf m = loc)
    (↑((LocalCore.memoryRefreshes (cpuCore w)).map Prod.fst) : Multiset _)
  exact h.bounds loc p.1 (middle finals refresh (prior_in_bounds (sourceExecutionRows (cpuBoundary w)) row inside))

private theorem ReplayInputs.localTouch (h : ReplayInputs w) {event : ExecutionRow SP1Prime}
    (live : event ∈ LocalCore.executionRows (cpuCore w)) {row : HintReadCoverage.Row (p := SP1Prime)}
    (selected : row ∈ wordsAt (cpuBoundary w).data (cpuWords w) event) :
    TouchOK (StateMsg.timeNat (event.edge (cpuBoundary w).data).1) (touch row).1 (touch row).2 ∧
    MemoryMsg.ClkBound (touch row).2 ∧ MemoryMsg.timeNat (touch row).1.1 < MemoryMsg.timeNat (touch row).2 := by
  obtain ⟨access,time,_⟩ := h.word_touch event selected
  have pulled : (touch row).1 ∈ (eventFacts (cpuBoundary w).data (cpuWords w) event).memPulls :=
    List.mem_append_right _ (List.mem_map_of_mem (f := fun x => (touch x).1) selected)
  have original := List.mem_map_of_mem (f := eventFacts (cpuBoundary w).data (cpuWords w)) live
  have prior := h.prior original pulled
  refine ⟨?_,access.pushLow,access.order prior.1⟩
  rw [← time]
  exact access.touch

/-- Every grouped physical word identifies its actual active HINT_READ handler and matching
CPU call. Clock uniqueness fixes that instruction at this same CPU event. -/
theorem ReplayInputs.wordOwner (h : ReplayInputs w) {event : ExecutionRow SP1Prime}
    (active : event ∈ LocalCore.executionRows (cpuCore w)) {word : HintReadCoverage.Row (p := SP1Prime)}
    (found : word ∈ wordsAt (cpuBoundary w).data (cpuWords w) event) :
    let host := hostWitness (supervisor (observed w))
    ∃ handler ∈ HostHintReadCoverage.activeEnvs (HostHintReadLocal.handlerTable host) (cpuBoundary w).data,
      ∃ env ∈ HostCallLedger.activeRows (HostLocalCore.hostCallTable host) (cpuBoundary w).data,
        HostCallLedger.call env = (HostHintReadCoverage.input handler).call ∧ event = .syscall (HostCallLedger.input env) := by
  let host := hostWitness (supervisor (observed w))
  let slot := packetSlot image source target final
  have owner := word_cpu_eight _ h.checked (slot.table (observed w)) (slot.table_component _) h.packet
    h.calls h.cursor h.words h.bytes word (List.mem_filter.mp found).1
  simp only [HostHintQueueBoundary.projected_data] at owner
  obtain ⟨handler,inHandler,env,live,call,sys,clock⟩ := owner
  have unique := LocalCore.executionRows_times_nodup_of_orderingChannels (cpuCore w) h.coreChecked h.cpu
  simp_rw [ExecutionRow.edge_setData _ (cpuCore w).data (cpuBoundary w).data] at unique
  have same := List.inj_on_of_nodup_map unique active sys (time_of_clock (cpuBoundary w).data _ _
    ((of_decide_eq_true (List.mem_filter.mp found).2).symm.trans clock.symm))
  exact ⟨handler,inHandler,env,live,call,same⟩

private theorem syscall_committed (core : EnsembleWitness (LocalCore.ensemble (p := SP1Prime) image source)) (valid : image.Valid)
    (checked : core.Constraints) (program : core.BalancedChannel programChannel.toRaw) {row : SyscallInstrsChip.Inputs F}
    (active : ExecutionRow.syscall row ∈ LocalCore.executionRows core) :
    Target.committedInROM (image.toGuestProgram valid) (rowOfMsg (SyscallInstrsChip.programMessage row)) := by
  simp only [LocalCore.executionRows,List.mem_append,List.mem_map] at active
  rcases active with (⟨_,_,impossible⟩ | ⟨_,_,impossible⟩) | ⟨call,member,eq⟩
  · cases impossible
  · cases impossible
  cases eq
  obtain ⟨mapped,real⟩ := List.mem_filter.mp member
  obtain ⟨physical,physicalMem,rfl⟩ := List.mem_map.mp mapped
  exact LocalCore.syscall_program_committed_of_balance valid core checked program physicalMem (of_decide_eq_true real)

/-- The original program ROM fixes every active ECALL row in the complete native assembly. -/
theorem ReplayInputs.syscall_program (h : ReplayInputs w) (valid : image.Valid) (row : SyscallInstrsChip.Inputs F)
    (active : ExecutionRow.syscall row ∈ LocalCore.executionRows (cpuCore w)) :
    Target.committedInROM (image.toGuestProgram valid) (rowOfMsg (SyscallInstrsChip.programMessage row)) :=
  syscall_committed (cpuCore w) valid h.coreChecked h.fetch active

private theorem ReplayInputs.disjoint (h : ReplayInputs w) {event : ExecutionRow SP1Prime}
    (active : event ∈ LocalCore.executionRows (cpuCore w)) {msg : MemoryMsg F}
    (emitted : msg ∈ (event.facts (cpuBoundary w).data).memPushes) {word : HintReadCoverage.Row (p := SP1Prime)}
    (found : word ∈ wordsAt (cpuBoundary w).data (cpuWords w) event) :
    MemoryMsg.locOf msg ≠ MemoryMsg.locOf (touch word).2 := by
  obtain ⟨_,_,env,_,_,same⟩ := h.wordOwner active found
  rw [same] at active emitted
  have actual := h.syscall_program h.valid _ active
  obtain ⟨index,location⟩ := syscall_register_pushes (HostCallLedger.input env) (syscall_operands_of_committed (HostCallLedger.input env) (image.toGuestProgram h.valid) actual) msg emitted
  rw [location]
  exact (ram_not_register _ (h.word_touch event found).1 index).symm

private theorem isChain_singleton {A : Type*} (R : A → A → Prop) (xs : List A) (bound : xs.length ≤ 1) :
    List.IsChain R xs := by
  cases xs with
  | nil => exact .nil
  | cons a xs => cases xs with
    | nil => exact .singleton _
    | cons b xs => simp at bound

private theorem event_aligned (h : ReplayInputs w) (event : ExecutionRow SP1Prime) (live : event ∈ LocalCore.executionRows (cpuCore w))
    (unique : ∀ loc, (((wordsAt (cpuBoundary w).data (cpuWords w) event).map touch).filter
      (fun t => decide (MemoryMsg.locOf t.2 = loc))).length ≤ 1) :
    ∃ aligned, AlignedFacts aligned (eventFacts (cpuBoundary w).data (cpuWords w) event) := by
  obtain ⟨base,facts⟩ := LocalCore.executionRows_aligned_of_channels h.valid (cpuCore w) h.coreChecked h.cpu.byte h.fetch live
  rw [event.facts_setData (cpuCore w).data (cpuBoundary w).data] at facts
  have added := fun r (m : r ∈ wordsAt (cpuBoundary w).data (cpuWords w) event) => h.localTouch live m
  rw [ExecutionRow.edge_eq_facts] at added
  have joined := append_aligned facts ((wordsAt (cpuBoundary w).data (cpuWords w) event).map touch)
    (fun t m => by obtain ⟨r,_,rfl⟩ := List.mem_map.mp m; rfl)
    (fun t m => by obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m; exact (added r inside).1)
    (fun loc => isChain_singleton _ _ (unique loc))
    (fun t m => by obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m; exact (added r inside).2.1)
    (fun t m => by obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m; exact (added r inside).2.2)
    (fun msg emitted t m => by obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m; exact h.disjoint live emitted inside)
  exact ⟨_, by simpa only [eventFacts,List.map_map,Function.comp_def] using joined⟩

private theorem ReplayInputs.reads (h : ReplayInputs w) (event : ExecutionRow SP1Prime)
    (live : event ∈ LocalCore.executionRows (cpuCore w)) : ReadsInWindow (eventFacts (cpuBoundary w).data (cpuWords w) event) := by
  have base := LocalCore.executionRows_readsInWindow_of_program h.valid _ h.coreChecked h.fetch live
  rw [event.facts_setData (cpuCore w).data (cpuBoundary w).data] at base
  intro pull mem
  rcases List.mem_append.mp mem with old | extra
  · exact base pull old
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp extra
  have window := (h.localTouch live m).1
  rw [ExecutionRow.edge_eq_facts] at window
  exact ⟨window.read_lo,window.read_hi⟩

/-- An accepted native witness determines a single exhaustive CPU walk between the exact
public State endpoints. Its Memory rows include all original register and RAM accesses
and every active HINT_READ word; refresh elimination preserves the genuine final frontier. -/
theorem native_grounding_carrier (w : EnsembleWitness (assembly image source target final)) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) : Nonempty (GroundingCarrier (cpuBoundary w)) := by
  let h := native_replay_inputs w ok fit raw
  obtain ⟨ordered,exhaustive,walk⟩ := HostLocalCore.executionRows_ordered_of_orderingChannels _
    (HostHintQueueBoundary.projected_constraints _ h.boundaryChecked) h.cpu
  simp only [HostHintQueueBoundary.projected_data,HostHintQueueBoundary.projected_publicInput] at walk
  obtain ⟨rows,align⟩ := align_facts (ordered.map (eventFacts (cpuBoundary w).data (cpuWords w))) (by
    intro original mem
    obtain ⟨event,active,rfl⟩ := List.mem_map.mp mem
    have live := exhaustive.mem_iff.mp active
    exact event_aligned h event live (native_word_fiber ok fit raw event live))
  have aggregate (loc : MemLoc) : pushesAt rows loc = pushesAt (sourceExecutionRows (cpuBoundary w)) loc ∧
      pullsAt rows loc = pullsAt (sourceExecutionRows (cpuBoundary w)) loc := by
    have ledger := rowAggregates_of_permutation (align.imp (fun _ _ x => x.memory)) loc
    rw [pushesAt_perm (exhaustive.map _) loc,pullsAt_perm (exhaustive.map _) loc] at ledger
    exact ledger
  have chronology := memory_chronology_of_bounds (cpuBoundary w) h.coreChecked h.cpu ordered exhaustive walk rows align (by
    intro loc msg mem
    rw [(aggregate loc).2] at mem
    exact h.bounds loc msg mem)
  apply grounding_carrier_of_channels (cpuBoundary w) h.coreChecked h.cpu h.reads ordered exhaustive walk rows align chronology
  intro loc
  rw [(aggregate loc).1,(aggregate loc).2]
  let slot := packetSlot image source target final
  exact execution_memory_frontier _ h.checked (slot.table (observed w)) (slot.table_component _) h.packet
    h.calls h.cursor h.words h.bytes h.cpu h.memory h.boundaries loc

/-- The incoming clock of each ordered physical CPU event is the start of its unique timeline position. -/
theorem native_carrier_clock {w : EnsembleWitness (assembly image source target final)} (carrier : GroundingCarrier (cpuBoundary w))
    (pos : Fin carrier.ordered.length) :
    StateMsg.timeNat (carrier.ordered[pos.val].edge (cpuBoundary w).data).1 = carrier.timeline.start pos.val := by
  rw [ExecutionRow.edge_eq_facts]
  exact carrier.time_of_ordered_at (List.getElem?_eq_getElem pos.isLt)

end SP1Clean.Export.WriteObservationAssembly
