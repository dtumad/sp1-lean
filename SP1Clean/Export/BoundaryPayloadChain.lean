import SP1Clean.Export.BoundaryPayloadSoundness
import SP1Clean.Export.ShardChain

/-! # Complete release executions from chains of accepted native shards

Each public local statement has its own heights and resource limits. The joining
relation compares complete realized snapshots and holds the image and commitment
banks fixed. It imposes no single-shard capacity on the concatenated execution.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine FormalModel.Shard
open InstalledAssembly (Context LocalStatement LinkedShards)

/-- Raw 130-table acceptance linked through both complete endpoints of every local statement. -/
def AcceptedChain :=
  LinkedShards LocalStatement.context (fun s => (assembly s.context).Statement .logUp s.header s.heights)

/-- The exact local release statements on a list of contexts and their supplied event tapes. -/
def AdmittedChain :=
  LinkedShards (Prod.fst : Context × List ExecutionEvent → Context) (fun p =>
    ReleaseStatementExecution p.1.limits SP1Prime p.1.commitments p.1.image p.1.source p.1.target p.2)

/-- Read and concatenate the authentic tapes of accepted shards, retaining each local release statement. -/
theorem AcceptedChain.soundness {image : ProgramImage} {commitments : CommitmentStatement}
    {source target : ExecutionSnapshot} {shards : List LocalStatement}
    (accepted : AcceptedChain image commitments source shards target) :
    ∃ tapes : List (List ExecutionEvent),
      List.Forall₂ (fun (s : LocalStatement) es => ExecutionFacts s.context s.header es ∧
        ReleaseStatementExecution s.context.limits SP1Prime commitments image s.context.source s.context.target es) shards tapes ∧
      (sp1Machine SP1Prime image).Trace source.realize tapes.flatten target.realize ∧
      ExecutionPath.Encoded (policy SP1Prime image) image.program source.realize tapes.flatten ∧
      ExecutionPath.ReleaseLinks (policy SP1Prime image) image.program source.realize tapes.flatten ∧
      commitments.Matches tapes.flatten := by
  induction shards generalizing source with
  | nil =>
    have same := (ExecutionSnapshot.equivalent_iff source target).mp accepted
    exact ⟨[],.nil,trace_iff_executionPath.mpr (ExecutionPath.nil_iff.mpr same.symm),
      ExecutionPath.encoded_nil,ExecutionPath.releaseLinks_nil,commitments.matches_nil⟩
  | cons s tail ih =>
    obtain ⟨imageEq,banksEq,joined,raw,rest⟩ := accepted
    obtain ⟨es,facts,release⟩ := Payload.soundness s.context raw
    obtain ⟨tapes,pieces,right,enc,links,banks⟩ := ih rest
    rw [imageEq,banksEq] at release
    have same := (ExecutionSnapshot.equivalent_iff ..).mp joined
    have left := release.1.1.1.2
    have encoded := release.1.1.2.1
    have linked := release.1.2
    rw [← same] at left encoded linked
    exact ⟨es :: tapes,.cons ⟨facts,release⟩ pieces,trace_iff_executionPath.mpr (left.append (trace_iff_executionPath.mp right)),
      (ExecutionPath.encoded_append_iff left).mpr ⟨encoded,enc⟩,
      (ExecutionPath.releaseLinks_append_iff left).mpr ⟨linked,links⟩,
      (commitments.matches_append _ _).mpr ⟨release.2.2,banks⟩⟩

/-- Booting a chain that ends with a stopped host yields the exact final HALT and its exit operand. -/
theorem AcceptedChain.boot_to_halt {image : ProgramImage} {commitments : CommitmentStatement}
    {input : HostInputs} {target : ExecutionSnapshot} {shards : List LocalStatement} {exit : BitVec 32}
    (accepted : AcceptedChain image commitments (image.executionBootSnapshot input) shards target)
    (stopped : target.host.exitCode = some exit) :
    ∃ (valid : image.Valid) (tapes : List (List ExecutionEvent)) (prefixEvents : List ExecutionEvent) (halt : CoreSyscallEvent),
      tapes.flatten = prefixEvents ++ [.syscall halt] ∧ halt.rawCode = 0 ∧ halt.arg1.setWidth 32 = exit ∧
      BootToHalt (policy SP1Prime image) image valid input tapes.flatten.length target.realize exit ∧
      (sp1Machine SP1Prime image).Trace (image.executionBoot input) tapes.flatten target.realize ∧
      commitments.Matches tapes.flatten ∧
      List.Forall₂ (fun (s : LocalStatement) es => ExecutionFacts s.context s.header es ∧
        ReleaseStatementExecution s.context.limits SP1Prime commitments image s.context.source s.context.target es) shards tapes := by
  obtain ⟨tapes,pieces,trace,_,_,declared⟩ := accepted.soundness
  have path := trace_iff_executionPath.mp trace
  rw [image.executionBootSnapshot_realize] at path
  obtain ⟨beforeHalt,_,halt,ending,_,_,code,operand⟩ := path.ends_in_halt (image.executionBoot_running input) stopped
  have valid : image.Valid := by
    cases shards with
    | nil =>
      have same := (ExecutionSnapshot.equivalent_iff ..).mp accepted
      rw [image.executionBootSnapshot_realize] at same
      have running := image.executionBoot_running input
      rw [same] at running
      cases running.symm.trans stopped
    | cons s rest =>
      obtain ⟨sameImage,_,_,_,_⟩ := accepted
      cases pieces with
      | cons localFacts _ => exact sameImage ▸ localFacts.1.executes.1.1.1
  exact ⟨valid,tapes,beforeHalt,halt,ending,code,operand,
    ⟨⟨_,rfl,by rwa [← image.program_eq valid]⟩,stopped⟩,trace_iff_executionPath.mpr path,declared,pieces⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
