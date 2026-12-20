module

public import SP1Clean.Export.NativeSailEndpoint
import SP1Clean.Proofs.Completeness.WriteStreamExecution
import SP1ToMathlib.MultisetWalk.Synchronization

/-! # The outgoing host output streams and hook journal on the physical mixed execution -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU
  HostHintReadLocal WriteSourceRegistry HostHintQueue WriteEffects WriteAllocation

variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private def dispatchDelta (paths : MemoryPaths) (image : ProgramImage) (source : ExecutionSnapshot) (d : Dispatch SP1Field) : WriteStreams :=
  WriteStreams.ofEvent d.route {source.host with replies := source.host.replies.drop (Address.toNat d.previous.replies)}
    ((paths.writeBytes? image source d).getD [])

private theorem delta_at {paths : MemoryPaths} {d : Dispatch SP1Field} {before after : HostState} {bytes : Bytes}
    (replies : before.replies = source.host.replies.drop (Address.toNat d.previous.replies))
    (read : paths.writeBytes? image source d = some bytes) (effect : d.route.Effect before bytes after) :
    (dispatchDelta paths image source d).Binds before after := by
  have bound := WriteStreams.ofEvent_binds effect
  unfold dispatchDelta
  rw [read, Option.getD_some]
  have same : WriteStreams.ofEvent d.route {source.host with replies := source.host.replies.drop (Address.toNat d.previous.replies)} bytes =
      WriteStreams.ofEvent d.route before bytes := by
    cases d.route <;> simp only [WriteStreams.ofEvent, replies]
  rwa [same]

private theorem stream_gap {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {paths : MemoryPaths} {last : ExecutionState}
    (execution : NativeRealizedExecution w valid c paths last) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (i : Fin c.ordered.length) (gap : ¬∃ row, c.ordered[i.val] = .syscall row ∧ (HostCallChip.message row).code.toBitVec64 = SyscallKind.write.code)
    {next : ExecutionState} (atNext : c.pairedTrajectory valid (i.val+1) = some next) :
    ∃ current, c.pairedTrajectory valid i.val = some current ∧ ({} : WriteStreams).Binds current.host next.host := by
  obtain ⟨current,atCut,ran⟩ := paired_predecessor i atNext
  have member := c.exhaustive.mem_iff.mp (List.getElem_mem i.isLt)
  have seen : c.events[i.val]? = some c.ordered[i.val].event := by
    simp only [ExecutionCarrier.events,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some]
  obtain ⟨a,b,before,step⟩ := execution.path.step_at seen
  obtain rfl : a = current := Option.some.inj (before.symm.trans atCut)
  obtain rfl : b = next := Option.some.inj (step.replay.symm.trans ran)
  refine ⟨a,before,?_⟩
  cases atRow : c.ordered[i.val] with
  | instruction row =>
    rw [atRow] at step
    cases step
    constructor <;> simp
  | halt row =>
    rw [atRow] at member step
    apply nonwrite_streams step
    change Word.toBitVec64 row.x5_memory.prev_value ≠ SyscallKind.write.code
    rw [(native_halt_inputs valid (native_replay_inputs w checked fit raw) member).code]
    decide
  | syscall row =>
    rw [atRow] at step
    apply nonwrite_streams step
    intro yes
    exact gap ⟨row,atRow,yes⟩

private theorem folded_streams {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    (ds.foldl (fun (s : WriteStreams) d => s.append (dispatchDelta paths image source d)) {}).Binds source.host last.host := by
  let stamp (d : Dispatch SP1Field) := c.timeline.stepOf (Address.toNat d.request.header.clock)
  let inv (n : ℕ) (s : WriteStreams) := ∀ current, c.pairedTrajectory valid n = some current → s.Binds source.host current.host
  have ranked (k : Fin ds.length) : stamp ds[k.val] = (position k).val := by
    change c.timeline.stepOf _ = _
    rw [← (writes.atCall k).1]
    exact c.timeline.stepOf_eq le_rfl (c.timeline.start_lt_of_lt (Nat.lt_succ_self _))
  have inc : ds.Pairwise (fun a b => stamp a < stamp b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj early
    rw [ranked ⟨i,hi⟩,ranked ⟨j,hj⟩]
    exact writes.increasing (show (⟨i,hi⟩ : Fin ds.length) < ⟨j,hj⟩ from early)
  have inside d (m : d ∈ ds) : stamp d < c.ordered.length := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    exact (ranked ⟨n,hn⟩).symm ▸ (position ⟨n,hn⟩).isLt
  have full := Multiset.Walk.synchronize_fold (fun (s : WriteStreams) d => s.append (dispatchDelta paths image source d)) stamp ds
    {} c.ordered.length inc inside inv (by
      intro current atStart
      obtain rfl : source.realize = current := Option.some.inj atStart
      constructor <;> simp [ExecutionSnapshot.realize]) (by
      intro d m s prior next atNext
      obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
      let k : Fin ds.length := ⟨n,hn⟩
      rw [ranked k] at prior atNext
      have pre : PrefixSteps c valid (position k).val := fun j early => execution.grounded j (early.trans (position k).isLt)
      have input := execution.grounded.cpu_inputs (position k) (position k).isLt
      obtain ⟨current,bytes,actual,before,after,read,effect,_⟩ := writes.cpu_step (native_replay_inputs w checked fit raw) k pre input.1 input.2
      obtain rfl := Option.some.inj (after.symm.trans atNext)
      obtain ⟨previous,_,_,reached,replies,_⟩ := writes.execute k pre
      obtain rfl := Option.some.inj (reached.symm.trans before)
      exact (prior previous before).append (delta_at replies read effect)) (by
      intro n hn missing s prior next after
      let i : Fin c.ordered.length := ⟨n,hn⟩
      obtain ⟨current,before,effect⟩ := stream_gap execution checked fit raw i (fun hit => by
        obtain ⟨k,eq,_⟩ := (writes.covers i).mp hit
        exact missing _ (List.getElem_mem k.isLt) ((ranked k).trans (congrArg Fin.val eq))) after
      have joined := (prior _ before).append effect
      simpa only [WriteStreams.append, List.append_nil] using joined)
  apply full last
  change executionTrajectory _ _ _ c.events c.ordered.length = _
  rw [executionTrajectory_after _ _ _ _ _ (by simp only [ExecutionCarrier.events, List.length_map, le_refl])]
  exact execution.path.replay

private theorem project_fold {R : Type*} (project : WriteStreams → Bytes) (parts : R → WriteStreams)
    (app : ∀ a b, project (a.append b) = project a ++ project b) (rows : List R) (start : WriteStreams) :
    project (rows.foldl (fun s d => s.append (parts d)) start) = project start ++ rows.flatMap (fun d => project (parts d)) := by
  induction rows generalizing start with
  | nil => simp
  | cons d ds ih => simp only [List.foldl_cons, ih, app, List.flatMap_cons, List.append_assoc]

private theorem stdout_chunk (route : WriteRoute) (source : HostState) (bytes : Bytes) :
    (WriteStreams.ofEvent route source bytes).stdout = if route = .stdout then bytes else [] := by cases route <;> rfl

private theorem stderr_chunk (route : WriteRoute) (source : HostState) (bytes : Bytes) :
    (WriteStreams.ofEvent route source bytes).stderr = if route = .stderr then bytes else [] := by cases route <;> rfl

private theorem public_chunk (route : WriteRoute) (source : HostState) (bytes : Bytes) :
    (WriteStreams.ofEvent route source bytes).publicOutput = if route = .publicValues then bytes else [] := by cases route <;> rfl

private theorem project_chunks {R : Type*} (project : WriteStreams → Bytes) (parts : R → WriteStreams) (payload : R → Bytes)
    (app : ∀ a b, project (a.append b) = project a ++ project b) (zero : project {} = [])
    (chunk : ∀ r, project (parts r) = payload r) (rows : List R) :
    project (rows.foldl (fun s d => s.append (parts d)) {}) = rows.flatMap payload := by
  exact (project_fold project parts app rows {}).trans
    ((congrArg₂ List.append zero (congrArg (rows.flatMap ·) (funext chunk))).trans (List.nil_append _))

private theorem routed_chunks {R : Type*} (select : R → WriteRoute) (state : R → HostState) (readBytes : R → Bytes) (rows : List R) :
    let trace := rows.foldl (fun (acc : WriteStreams) d => acc.append (WriteStreams.ofEvent (select d) (state d) (readBytes d))) {}
    let bytes := fun r : WriteRoute => rows.flatMap (fun d => if select d = r then readBytes d else [])
    trace.stdout = bytes .stdout ∧ trace.stderr = bytes .stderr ∧ trace.publicOutput = bytes .publicValues :=
  ⟨project_chunks _ _ _ (fun _ _ => rfl) rfl (fun d => stdout_chunk (select d) (state d) (readBytes d)) rows,
   project_chunks _ _ _ (fun _ _ => rfl) rfl (fun d => stderr_chunk (select d) (state d) (readBytes d)) rows,
   project_chunks _ _ _ (fun _ _ => rfl) rfl (fun d => public_chunk (select d) (state d) (readBytes d)) rows⟩

private theorem output_fields (paths : MemoryPaths) (image : ProgramImage) (source : ExecutionSnapshot)
    (ds : List (Dispatch SP1Field)) (s : WriteStreams) (total : ∀ d ∈ ds, ∃ bytes, paths.writeBytes? image source d = some bytes)
    (output : paths.output? image source .stdout ds = some s.stdout ∧ paths.output? image source .stderr ds = some s.stderr ∧
      paths.output? image source .publicValues ds = some s.publicOutput) :
    let trace := ds.foldl (fun (acc : WriteStreams) d => acc.append (dispatchDelta paths image source d)) {}
    trace.stdout = s.stdout ∧ trace.stderr = s.stderr ∧ trace.publicOutput = s.publicOutput := by
  have chunks := routed_chunks (fun d : Dispatch SP1Field => d.route)
    (fun d => {source.host with replies := source.host.replies.drop (Address.toNat d.previous.replies)})
    (fun d => (paths.writeBytes? image source d).getD []) ds
  have read := paths.output_of_reads image source ds
  exact ⟨chunks.1.trans (Option.some.inj ((read .stdout total).symm.trans output.1)),
    chunks.2.1.trans (Option.some.inj ((read .stderr total).symm.trans output.2.1)),
    chunks.2.2.trans (Option.some.inj ((read .publicValues total).symm.trans output.2.2))⟩

private theorem same_streams {source last target : HostState} {trace s : WriteStreams}
    (bound : trace.Binds source last) (supplied : s.Binds source target)
    (bytes : trace.stdout = s.stdout ∧ trace.stderr = s.stderr ∧ trace.publicOutput = s.publicOutput)
    (replies : last.replies = target.replies) :
    last.stdout = target.stdout ∧ last.stderr = target.stderr ∧ last.io.publicOutput = target.io.publicOutput ∧
      last.replies = target.replies ∧ last.requests = target.requests := by
  have hooks : trace.hooks = s.hooks := by
    apply List.append_cancel_right (bs := target.replies)
    rw [← replies, ← bound.replies, replies, supplied.replies]
  exact ⟨bound.stdout.trans ((congrArg (source.stdout ++ ·) bytes.1).trans supplied.stdout.symm),
    bound.stderr.trans ((congrArg (source.stderr ++ ·) bytes.2.1).trans supplied.stderr.symm),
    bound.publicOutput.trans ((congrArg (source.io.publicOutput ++ ·) bytes.2.2).trans supplied.publicOutput.symm),
    replies,bound.requests.trans ((congrArg (fun hs : List HookReply => source.requests ++ hs.map HookReply.request) hooks).trans supplied.requests.symm)⟩

/-- Actual guest reads, their ordered public byte streams, and the checked hook count
identify all five mutable WRITE transcript fields with the supplied target. -/
theorem NativeRealizedExecution.target_streams {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} {last : ExecutionState} {store : Store}
    (execution : NativeRealizedExecution w valid c paths last) (writes : SailWrites w valid c ds paths position)
    (tape : ObservedWriteTape w store ds) (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (output : let s := WriteStreams.fromEndpoints source.host target.host
      paths.output? image source .stdout ds = some s.stdout ∧ paths.output? image source .stderr ds = some s.stderr ∧
      paths.output? image source .publicValues ds = some s.publicOutput) :
    last.host.stdout = target.host.stdout ∧ last.host.stderr = target.host.stderr ∧ last.host.io.publicOutput = target.host.io.publicOutput ∧
    last.host.replies = target.host.replies ∧ last.host.requests = target.host.requests := by
  let s := WriteStreams.fromEndpoints source.host target.host
  let part := dispatchDelta paths image source
  let trace := ds.foldl (fun (acc : WriteStreams) d => acc.append (part d)) {}
  have bound : trace.Binds source.host last.host := folded_streams execution writes checked fit raw
  have total (d) (m : d ∈ ds) : ∃ bytes, paths.writeBytes? image source d = some bytes := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    let k : Fin ds.length := ⟨n,hn⟩
    obtain ⟨_,bytes,_,_,_,read,_⟩ := writes.execute k (fun j early => execution.grounded j (early.trans (position k).isLt))
    exact ⟨bytes,read⟩
  have replies := replayEvents?_hook_replies execution.path.replay
  change last.host.replies = source.host.replies.drop _ at replies
  rw [writes.hook_count checked tape,tape.endpoints.replies,List.drop_left] at replies
  exact same_streams bound tape.endpoints (output_fields paths image source ds s total output) replies

end SP1Clean.Export.WriteObservationAssembly
