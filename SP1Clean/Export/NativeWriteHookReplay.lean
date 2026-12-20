module

public import SP1Clean.Export.NativeWritePositions
public import SP1Clean.Semantics.Host.HookReplyReplay
import SP1ToMathlib.ListCountPositions

/-! # Every genuine WRITE succeeds on the actual host reached at its CPU cut -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU WriteEffects
attribute [local irreducible] WriteSourceRegistry.withSources preprocessing assembly SnapshotMemoryEnsemble.inventory
  OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}

private theorem record_hooks (s : StreamCounts) (r : WriteRoute) (n : Nat) :
    (s.record r n).hooks = s.hooks + r.consumesReply.toNat := by cases r <;> rfl

private theorem fold_count {A S : Type*} (step : S → A → S) (counter : S → Nat) (selected : A → Bool)
    (advance : ∀ s a, counter (step s a) = counter s + (selected a).toNat) (xs : List A) (s : S) :
    counter (xs.foldl step s) = counter s + xs.countP selected := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih,advance,List.countP_cons]
    cases selected a
    · simp
    · simp only [Bool.toNat_true,ite_true]
      omega

private theorem fold_routes {A : Type*} (route : A → WriteRoute) (length : A → Nat) (xs : List A) (s : StreamCounts) :
    (xs.foldl (fun n a => n.record (route a) (length a)) s).hooks = s.hooks + xs.countP (fun a => (route a).consumesReply) :=
  fold_count (fun n a => n.record (route a) (length a)) StreamCounts.hooks
    (fun a => (route a).consumesReply) (fun n a => record_hooks n (route a) (length a)) xs s

private theorem hooks_count (ds : List (Dispatch SP1Field)) (s : StreamCounts) :
    (dispatchCounts ds s).hooks = s.hooks + ds.countP (fun d => d.route.consumesReply) :=
  fold_routes Dispatch.route (fun d => d.request.header.length.toNat) ds s

private theorem hook_at {c : GroundingCarrier (cpuBoundary w)} {i : Fin c.ordered.length} {d : Dispatch SP1Field}
    (h : DispatchAt c i d) : d.route.consumesReply = consumesHookReply c.ordered[i.val].event := by
  obtain ⟨_,input,event,code,descriptor,_,_⟩ := h
  rw [event]
  change _ = (decide (Word.toBitVec64 (HostCallChip.message input).code = SyscallKind.write.code) &&
    (WriteRoute.ofDescriptor (Word.toBitVec64 (HostCallChip.message input).arg1)).consumesReply)
  have fixed : Word.toBitVec64 (#v[2,0,0,0] : Word SP1Field) = SyscallKind.write.code := by decide
  rw [code,descriptor,fixed,show decide (SyscallKind.write.code = SyscallKind.write.code) = true from decide_eq_true rfl,Bool.true_and]
  rfl

private theorem write_of_hook (checked : w.Constraints) {c : GroundingCarrier (cpuBoundary w)} {i : Fin c.ordered.length}
    (hook : consumesHookReply c.ordered[i.val].event = true) :
    ∃ input, c.ordered[i.val] = .syscall input ∧ (HostCallChip.message input).code.toBitVec64 = SyscallKind.write.code := by
  cases eq : c.ordered[i.val] with
  | instruction input => rw [eq] at hook; exact Bool.noConfusion hook
  | halt input =>
    have live := c.exhaustive.mem_iff.mp (eq ▸ List.getElem_mem i.isLt)
    change ExecutionRow.halt input ∈ LocalCore.executionRows (cpuCore w) at live
    have active : input ∈ activeSystemRows (LocalCore.systemTable (cpuCore w) 2) (haltRow (cpuCore w).data) (·.is_real) := by
      simpa [LocalCore.executionRows] using live
    have old := supervisor_constraints _ ((observed_constraints w).mp checked)
    have coreChecked := HostLocalCore.localWitness_constraints _ (HostHintQueueBoundary.projected_constraints _
      (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ old)))
    have zero := HostQueueCPUReplay.halt_code (cpuCore w) coreChecked input active
    rw [eq] at hook
    simp only [ExecutionRow.event,consumesHookReply,Bool.and_eq_true,decide_eq_true_eq] at hook
    have code := hook.1
    change Word.toBitVec64 input.x5_memory.prev_value = SyscallKind.write.code at code
    rw [zero] at code
    exact (show (0 : BitVec 64) ≠ SyscallKind.write.code by decide) code |>.elim
  | syscall input =>
    rw [eq] at hook
    simp only [ExecutionRow.event,consumesHookReply,Bool.and_eq_true,decide_eq_true_eq] at hook
    exact ⟨input,rfl,hook.1⟩

private theorem current_replies {c : GroundingCarrier (cpuBoundary w)} (checked : w.Constraints)
    {ds : List (Dispatch SP1Field)} {store : Store} (tape : ObservedWriteTape w store ds) (valid : image.Valid)
    (position : Fin ds.length → Fin c.ordered.length) (inc : StrictMono position)
    (att : ∀ k, DispatchAt c (position k) ds[k.val])
    (covers : ∀ i : Fin c.ordered.length, (∃ input, c.ordered[i.val] = .syscall input ∧ (HostCallChip.message input).code.toBitVec64 = SyscallKind.write.code) →
      ∃ k, position k = i)
    (k : Fin ds.length) {current : ExecutionState} (present : c.pairedTrajectory valid (position k).val = some current) :
    current.host.replies = source.host.replies.drop (Address.toNat ds[k.val].previous.replies) := by
  have count := List.countP_take_of_positions ds c.ordered (fun d => d.route.consumesReply)
    (fun r => consumesHookReply r.event) position inc (fun j => hook_at (att j))
    (fun j selected => covers j (write_of_hook checked selected)) k
  have ordinal := congrArg StreamCounts.hooks (tape.positions k)
  change Address.toNat ds[k.val].previous.replies = (dispatchCounts (ds.take k.val)).hooks at ordinal
  rw [hooks_count] at ordinal
  have actual := replayEvents?_hook_replies present
  change current.host.replies = source.host.replies.drop (((c.ordered.map ExecutionRow.event).take (position k).val).countP consumesHookReply) at actual
  rw [← List.map_take,List.countP_map] at actual
  change current.host.replies = source.host.replies.drop ((c.ordered.take (position k).val).countP (fun r => consumesHookReply r.event)) at actual
  simpa only [ordinal,Nat.zero_add,count] using actual

private theorem ready_effect (route : WriteRoute) (host : HostState) (bytes : Bytes)
    (ready : ∀ fd, route = .hook fd → ∃ reply, host.replies[0]? = some reply ∧ reply.request = ⟨fd,bytes⟩) :
    ∃ after, route.Effect host bytes after := by
  cases route with
  | stdout | stderr | publicValues | hint | ignored => exact ⟨_,rfl⟩
  | hook fd =>
    obtain ⟨⟨request,hints⟩,head,req⟩ := ready fd rfl
    cases found : host.replies with
    | nil => simp [found] at head
    | cons r rest =>
      rw [found] at head
      obtain rfl := Option.some.inj head
      exact ⟨_,hints,rest,req ▸ found,rfl⟩

/-- Exact ordered WRITE positions, their incoming reply queues and the complete host
effects computed by the interpreter at each grounded CPU prefix. -/
structure SailWrites (w : EnsembleWitness (native image source target)) (valid : image.Valid)
    (c : GroundingCarrier (cpuBoundary w)) (ds : List (Dispatch SP1Field)) (paths : MemoryPaths)
    (position : Fin ds.length → Fin c.ordered.length) : Prop where
  /-- Chronological dispatcher positions are strictly increasing in the CPU sequence. -/
  increasing : StrictMono position
  /-- The original x5, x10, x11, result and incoming time select this physical WRITE. -/
  atCall : ∀ k, DispatchAt c (position k) ds[k.val]
  /-- Every genuine CPU WRITE is the image of exactly one dispatcher occurrence. -/
  covers : ∀ i : Fin c.ordered.length, (∃ input, c.ordered[i.val] = .syscall input ∧ (HostCallChip.message input).code.toBitVec64 = SyscallKind.write.code) ↔
    ∃! k, position k = i
  /-- The semantic interpreter succeeds with the complete actual input and host transition.
  The incoming supplied reply is indexed by the count of earlier hooks on the same CPU tape. -/
  execute : ∀ k, PrefixSteps c valid (position k).val → ∃ current bytes after,
    c.pairedTrajectory valid (position k).val = some current ∧
    current.host.replies = source.host.replies.drop (Address.toNat ds[k.val].previous.replies) ∧
    paths.writeBytes? image source ds[k.val] = some bytes ∧ ds[k.val].route.Effect current.host bytes after ∧
    current.host.executeKind (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) .write
      ds[k.val].request.header.descriptor.toBitVec64 ds[k.val].request.header.address.toBitVec64 = some ⟨after,none⟩

/-- The number of hooks on the actual CPU tape equals the whole verified reply prefix,
including hooks that consume one reply and return zero buffers. -/
theorem SailWrites.hook_count {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) {store : Store} (tape : ObservedWriteTape w store ds) :
    c.events.countP consumesHookReply = (WriteStreams.fromEndpoints source.host target.host).hooks.length := by
  have count := List.countP_of_positions ds c.ordered (fun d => d.route.consumesReply)
    (fun row => consumesHookReply row.event) position writes.increasing.injective (fun k => hook_at (writes.atCall k))
    (fun j yes => ((writes.covers j).mp (write_of_hook checked yes)).exists)
  have total := congrArg StreamCounts.hooks tape.totals
  change (dispatchCounts ds).hooks = _ at total
  rw [hooks_count, Nat.zero_add] at total
  simpa only [ExecutionCarrier.events, List.countP_map, Function.comp_def, StreamCounts.ofStreams] using count.symm.trans total

private theorem source_reply {paths : MemoryPaths} {store : Store} {d : Dispatch SP1Field}
    (inputs : RealizedWriteInput paths image source target store d) {bytes : Bytes}
    (read : paths.writeBytes? image source d = some bytes) (fd : BitVec 32) (selected : d.route = .hook fd) :
    ∃ reply, source.host.replies[Address.toNat d.previous.replies]? = some reply ∧ reply.request = ⟨fd,bytes⟩ := by
  obtain ⟨_,data,fromMemory,_,_,hook⟩ := inputs
  obtain ⟨reply,found,_,request⟩ := hook fd selected
  have same : data = bytes := Option.some.inj (fromMemory.symm.trans read)
  exact ⟨reply,found,same ▸ request⟩

private theorem positive_write {position : Option ExecutionState} {buffer : Option Bytes} {execute : ExecutionState → Option HostEffect}
    {remaining : List HookReply} (route : WriteRoute)
    (found : ∃ current bytes, position = some current ∧ buffer = some bytes ∧ ∀ effect,
      execute current = some effect ↔ ∃ after, route.Effect current.host bytes after ∧ effect = ⟨after,none⟩)
    (atCut : ∀ current, position = some current → current.host.replies = remaining)
    (authentic : ∀ bytes, buffer = some bytes → ∀ fd, route = .hook fd →
      ∃ reply, remaining[0]? = some reply ∧ reply.request = ⟨fd,bytes⟩) :
    ∃ current bytes after, position = some current ∧ current.host.replies = remaining ∧ buffer = some bytes ∧
      route.Effect current.host bytes after ∧ execute current = some ⟨after,none⟩ := by
  obtain ⟨current,bytes,there,read,agreement⟩ := found
  have queue := atCut current there
  have ready (fd) (selected : route = .hook fd) : ∃ reply, current.host.replies[0]? = some reply ∧ reply.request = ⟨fd,bytes⟩ := by
    rw [queue]
    exact authentic bytes read fd selected
  obtain ⟨after,effect⟩ := ready_effect route current.host bytes ready
  exact ⟨current,bytes,after,there,queue,read,effect,(agreement _).mpr ⟨after,effect,rfl⟩⟩

private theorem drop_reply {rs : List HookReply} {n : Nat} {request : HookRequest}
    (found : ∃ r, rs[n]? = some r ∧ r.request = request) :
    ∃ r, (rs.drop n)[0]? = some r ∧ r.request = request := by
  simpa only [List.getElem?_drop,Nat.add_zero] using found

private theorem execute_at (cpu : ReplayInputs w) (coverage : DispatchReadCoverage w) {paths : MemoryPaths}
    (replay : RealizedMemoryReplay w paths) (authentic : ReceiptsAuthentic w paths) (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid)
    {d : Dispatch SP1Field} {i : Fin c.ordered.length} (physical : d ∈ physicalDispatches (observed w)) (atCall : DispatchAt c i d)
    {store : Store} (inputs : RealizedWriteInput paths image source target store d)
    (replies : ∀ current, c.pairedTrajectory valid i.val = some current → current.host.replies = source.host.replies.drop (Address.toNat d.previous.replies))
    (earlier : PrefixSteps c valid i.val) : ∃ current bytes after, c.pairedTrajectory valid i.val = some current ∧
      current.host.replies = source.host.replies.drop (Address.toNat d.previous.replies) ∧ paths.writeBytes? image source d = some bytes ∧
      d.route.Effect current.host bytes after ∧ current.host.executeKind (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) .write
        d.request.header.descriptor.toBitVec64 d.request.header.address.toBitVec64 = some ⟨after,none⟩ := by
  exact positive_write (execute := fun current => current.host.executeKind (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) .write
    d.request.header.descriptor.toBitVec64 d.request.header.address.toBitVec64) d.route
    (replay.sail_write_execution cpu coverage authentic c valid physical atCall earlier) replies
    (fun _ read fd selected => drop_reply (source_reply inputs read fd selected))

/-- On the exact physical tape, every WRITE interpreted at its grounded incoming CPU cut
succeeds with its authentic complete host effect. Hook reply availability follows from the
earlier actual CPU events and the source snapshot, including hooks returning no buffers. -/
theorem ObservedWriteTape.sail_writes (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (cpu : ReplayInputs w)
    {ds : List (Dispatch SP1Field)} {store : Store} (tape : ObservedWriteTape w store ds)
    {paths : MemoryPaths} (replay : RealizedMemoryReplay w paths) (authentic : ReceiptsAuthentic w paths)
    (inputs : ∀ d ∈ ds, RealizedWriteInput paths image source target store d)
    (c : GroundingCarrier (cpuBoundary w)) (valid : image.Valid) :
    ∃ position, SailWrites w valid c ds paths position := by
  obtain ⟨position,inc,att,all⟩ := tape.all_cpu_positions checked fit raw c
  refine ⟨position,inc,att,all,?_⟩
  intro k
  have live := List.getElem_mem (l := ds) k.isLt
  exact execute_at cpu (native_dispatch_read_coverage w checked fit raw) replay authentic c valid (tape.exhaustive.mem_iff.mp live) (att k) (inputs _ live)
    (fun _ => current_replies checked tape valid position inc att (fun i h => ((all i).mp h).exists) k)

/-- The raw native witness supplies the exhaustive CPU, authenticated source memory,
unique persistent store and every actual WRITE transition on their common tape. -/
theorem native_sail_write_order (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    ∃! store, PersistentQueue w store ∧ ∃ (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
      (ds : List (Dispatch SP1Field)) (paths : MemoryPaths) (position : Fin ds.length → Fin c.ordered.length),
      ObservedWriteTape w store ds ∧ RealizedMemoryReplay w paths ∧ SailWrites w valid c ds paths position ∧
      let streams := WriteStreams.fromEndpoints source.host target.host
      paths.output? image source .stdout ds = some streams.stdout ∧ paths.output? image source .stderr ds = some streams.stderr ∧
        paths.output? image source .publicValues ds = some streams.publicOutput := by
  obtain ⟨store,⟨stored,ds,paths,tape,replay,inputs,streams⟩,_⟩ := native_realized_write_tape w checked fit raw
  have h := native_replay_inputs w checked fit raw.effects
  have valid := (LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte).2.1.1.1
  obtain ⟨c⟩ := h.grounding_carrier
  obtain ⟨position,executed⟩ := tape.sail_writes checked fit raw.effects h replay (replay.receipts checked fit raw) inputs c valid
  refine ⟨store,⟨stored,valid,c,ds,paths,position,tape,replay,executed,streams⟩,?_⟩
  intro other witness
  obtain ⟨_,_,unique⟩ := native_persistent_queue_unique w checked fit raw.effects
  exact (unique other witness.1).trans (unique store stored).symm

end SP1Clean.Export.WriteObservationAssembly
