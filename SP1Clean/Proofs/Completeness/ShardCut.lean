module

public import SP1Clean.Proofs.Completeness.SparseTape
public import SP1Clean.FormalModel.ShardRelease
import SP1Clean.FormalModel.ShardResources
import SP1Clean.Semantics.Execution.ExecutionFrame

/-! # Reconstructing a finite boundary at an arbitrary release tape cut

Sparse replay computes the entire intermediate Sail, host and clock snapshot. A nonempty
suffix authenticates its initial PC by fetching from the protected ROM. An empty suffix
inherits the admitted final PC, which may lie outside the ROM.
-/

public section

namespace SP1Clean.TraceGen.SparseTape
open Semantics Machine LeanRV64D FormalModel.Shard
variable {p : Nat} {image : ProgramImage} {source middle target : ExecutionSnapshot} {rest : List ExecutionEvent}

private theorem cut_pc (path : ExecutionPath (policy p image) image.program middle.realize rest target.realize)
    (cfg : SailConfigured middle.sail.realize) (loaded : RomLoaded image.program middle.sail.realize)
    (finalPc : target.pc.toNat < NativeLayout.guestMemory.upper) : middle.pc.toNat < NativeLayout.guestMemory.upper := by
  cases rest with
  | nil =>
    have same := congrArg (fun (s : ExecutionState) => (s.sail.regs.get? Register.PC).getD 0) (ExecutionPath.nil_iff.mp path)
    change target.pc = middle.pc at same
    exact same ▸ finalPc
  | cons head tail =>
    cases path with
    | cons step _ =>
      obtain ⟨pc,word,atPc,fetched,_⟩ := step.fetch_eq cfg loaded
      obtain ⟨entry,found,_⟩ := Option.map_eq_some_iff.mp fetched
      have same : entry.1 = pc := by simpa using List.find?_some found
      have bound := (image.program.rom_in_window entry (List.mem_of_find?_eq_some found)).2
      change middle.sail.registers.get? Register.PC = some pc at atPc
      simp only [ExecutionSnapshot.pc,atPc,Option.getD_some]
      rw [same] at bound
      change pc.toNat < 2^48
      omega

private theorem cut_source (initial : ExecutionSourceValid image source)
    (cfg : SailConfigured middle.sail.realize) (loaded : RomLoaded (image.toGuestProgram initial.1.1) middle.sail.realize)
    (clock : middle.clock < 2^48) (pc : middle.pc.toNat < 2^48) : ExecutionSourceValid image middle := by
  have configured : SailConfigured middle.sail.skeleton := configured_with_memory cfg _
  refine ⟨⟨initial.1.1,initial.1.2.1,middle.sail.memorySnapshot_valid,?_⟩,configured,clock,pc⟩
  intro entry member i
  have value := loaded _ _ (image.fetchWord_of_mem initial.1.1 member) i
  have bound := (initial.1.1.2.1 entry member).2.1.2
  change entry.1.toNat + 4 ≤ 2^48 at bound
  have read := (middle.sail.memorySnapshot_realizes configured.init).2 (entry.1.toNat + i)
    (by have := i.isLt; omega)
  exact Option.some.inj (read.symm.trans value)

/-- Every cut of an admissible Sail tape has a finite replayed boundary. Both pieces
inherit the original resource limits, including peak occupancy at the shared cut. -/
theorem split_admissible {limits : ResourceLimits} {events : List ExecutionEvent}
    (run : AdmissibleExecution limits p image source target events) (cut : Nat) :
    ∃ middle, ExecutionSnapshot.replayNative? (policy p image) image.program source (events.take cut) = some middle ∧
      AdmissibleExecution limits p image source middle (events.take cut) ∧
      AdmissibleExecution limits p image middle target (events.drop cut) := by
  obtain ⟨⟨valid,path⟩,encoded,work,incoming,outgoing,lastClock,lastPc⟩ := run
  obtain ⟨state,left,right,leftWork,rightWork⟩ := path.resources_split work cut
  obtain ⟨leftEncoded,rightEncoded⟩ := (ExecutionPath.encoded_append_iff (second := events.drop cut) left).mp (by simpa using encoded)
  obtain ⟨mid,replayed,rfl⟩ := (replayNative?_iff p image source state (events.take cut) valid).mpr ⟨left,leftEncoded⟩
  have prefixRun : Executes p image source mid (events.take cut) := ⟨valid,left⟩
  obtain ⟨cfg,rom,_⟩ := prefixRun.frame
  have loaded := rom
  rw [image.program_eq valid.1.1] at loaded
  have middleClock : mid.clock < 2^48 := by
    have clock := right.clock
    change target.clock = mid.clock + _ at clock
    change target.clock < 2^48 at lastClock
    omega
  have middlePc := cut_pc right cfg rom lastPc
  have midValid := cut_source valid cfg loaded middleClock middlePc
  have middleFits := left.endpoint_fits incoming leftWork
  exact ⟨mid,replayed,⟨prefixRun,leftEncoded,leftWork,incoming,middleFits,middleClock,middlePc⟩,
    ⟨⟨midValid,right⟩,rightEncoded,rightWork,middleFits,outgoing,lastClock,lastPc⟩⟩

/-- Every cut of a release tape preserves its immutable commitments and the released link-write
condition on each side. Sparse replay supplies the same complete intermediate snapshot. -/
theorem split_release {limits : ResourceLimits} {commitments : CommitmentStatement}
    {events : List ExecutionEvent} (run : ReleaseStatementExecution limits p commitments image source target events) (cut : Nat) :
    ∃ middle, ExecutionSnapshot.replayNative? (policy p image) image.program source (events.take cut) = some middle ∧
      ReleaseStatementExecution limits p commitments image source middle (events.take cut) ∧
      ReleaseStatementExecution limits p commitments image middle target (events.drop cut) := by
  obtain ⟨mid,replayed,left,right⟩ := split_admissible run.1.1 cut
  obtain ⟨leftLinks,rightLinks⟩ := (ExecutionPath.releaseLinks_append_iff (second := events.drop cut) left.1.2).mp
    (by simpa using run.1.2)
  obtain ⟨leftCommit,rightCommit⟩ := (commitments.matches_append (events.take cut) (events.drop cut)).mp
    (by simpa using run.2.2)
  exact ⟨mid,replayed,⟨⟨left,leftLinks⟩,run.2.1,leftCommit⟩,⟨⟨right,rightLinks⟩,run.2.1,rightCommit⟩⟩

/-- A bounded release execution admits an additional identity record at its exact
target, including the stopped state used for deferred global memory. -/
theorem identity_after {limits : ResourceLimits} {banks : CommitmentStatement} {events : List ExecutionEvent}
    (run : ReleaseStatementExecution limits p banks image source target events) :
    ReleaseStatementExecution limits p banks image target target [] := by
  have exec := run.1.1.1
  obtain ⟨cfg,rom,_⟩ := exec.frame
  have loaded := rom
  rw [image.program_eq exec.1.1.1] at loaded
  obtain ⟨_,_,_,fits,clock,pc⟩ := run.1.1.2
  exact ⟨⟨admissibleExecution_identity_iff.mpr ⟨cut_source exec.1 cfg loaded clock pc, fits⟩,
    ExecutionPath.releaseLinks_nil⟩,run.2.1,banks.matches_nil⟩

end SP1Clean.TraceGen.SparseTape
