import SP1Clean.Export.WriteSparseByteCapacity
import SP1Clean.Export.InstalledFixedPreset
import SP1Clean.Proofs.Completeness.QuietWordIntervals

/-! # A single read-only WRITE near the sparse RAM capacity boundary

The selected descriptor ignores its result after the guest buffer is read. The guest
memory contains one nonzero byte at the ECALL instruction, so both complete endpoints
remain small. The proof handles the large zero buffer pointwise.
-/

namespace SP1CleanTest.Alignment.Core.SparseWriteCapacity
open SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.Soundness.Target LeanRV64D
open FormalModel.Shard SP1Clean.Export

private def byteCount : ℕ := 8 * (2 ^ 24 + 1)
private def image : ProgramImage := ⟨[(65536,0x73)],65536,[]⟩
private def source : ExecutionSnapshot where
  sail := {
    registers := ((((configuredState 65536).regs.insert .x5 2).insert .x10 0).insert .x11 131072).insert .x12 (BitVec.ofNat 64 byteCount)
    memory := ⟨[(65536,0x73)]⟩ }
  host := {}
  clock := 9
private def call : HostExecution := ⟨.write,0,131072,2,⟨source.host,none⟩⟩
private def target : ExecutionSnapshot := ⟨call.applySnapshot source.sail 65536,source.host,273⟩
private def event := call.toEvent source.clock 65536
private def bytes := List.replicate byteCount (0 : BitVec 8)

private theorem observed : source.sail.readContext.readGuest? (policy SP1Prime image).memory 131072 byteCount = some bytes := by
  apply (HostReadContext.readGuest?_eq_some_iff ..).mpr
  refine ⟨by decide,by decide,List.length_replicate,?_⟩
  intro i inside
  have small : i < byteCount := by simpa only [bytes,List.length_replicate] using inside
  have valid : 131072 + i < 2 ^ 48 := by unfold byteCount at small; omega
  rw [show source.sail.readContext.byte (131072 + i) = some (source.sail.memory.read (131072 + i)) by
    change (if _ then _ else _) = _; rw [ite_eq_left valid]]
  apply congrArg some
  have missing (entry : ℕ × BitVec 8) (listed : entry ∈ source.sail.memory.entries) : entry.1 ≠ 131072 + i := by
    change entry ∈ [(65536,0x73)] at listed
    obtain rfl := List.mem_singleton.mp listed
    change 65536 ≠ 131072 + i
    omega
  rw [ByteMemory.read_eq_zero_of_absent _ _ missing]
  simp only [bytes,List.getElem_replicate]

private theorem ran : source.host.run (policy SP1Prime image) source.sail.readContext = some call := by
  apply (HostState.run_eq_some_iff ..).mpr
  refine ⟨rfl,by native_decide,by native_decide,by native_decide,rfl,?_⟩
  apply (HostState.execute_write_iff ..).mpr
  exact ⟨BitVec.ofNat 64 byteCount,bytes,source.host,by native_decide,observed,rfl,rfl⟩

private theorem step : ExecutionStep (policy SP1Prime image) image.program source.realize (.syscall event) target.realize := by
  apply ExecutionSnapshot.hostStep?_sound rfl
  have atPC : source.sail.registers.get? .PC = some 65536 := by native_decide
  have fetched : image.program.fetchWord 65536 = some ECALL_ENC := by native_decide
  simp only [ExecutionSnapshot.hostStep?,atPC,bind,Option.bind_some,fetched,↓reduceIte,ran]
  rfl

/-- A one-call shard reading 128 MiB plus one word obeys every current fixed-provider semantic ceiling. -/
theorem admissible : ReleaseAdmissibleExecution InstalledAssembly.fixedProviderPreset SP1Prime image source target [.syscall event] := by
  refine ⟨⟨⟨(checkExecutionSource_iff _ _).mp (by native_decide),.cons step (.nil _)⟩,?_,?_,?_,?_,by decide,by native_decide⟩,
    ExecutionPath.releaseLinks_of_no_ordinary (by simp)⟩
  · rw [ExecutionPath.encoded_cons_iff step]
    exact ⟨⟨by change 9 % 8 = 1; decide,by simp⟩,ExecutionPath.encoded_nil⟩
  · rw [executionResources_cons step,executionResources_nil,ResourceUsage.combine_zero,
      ExecutionSnapshot.resources_realize,ExecutionSnapshot.resources_realize,ExecutionSnapshot.eventResources_realize]
    intro kind
    cases kind <;> simp only [ResourceUsage.combine,HostState.eventResources,ran] <;> native_decide
  · rw [ExecutionSnapshot.resources_realize]
    intro kind
    cases kind <;> native_decide
  · rw [ExecutionSnapshot.resources_realize]
    intro kind
    cases kind <;> native_decide

open TraceGen

/-- The actual mixed compiler emits only register accesses for this admitted WRITE. Its entire
guest buffer therefore uses one fixed opening in the quiet-region construction. -/
theorem one_quiet_opening :
    ∃ rows, routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize [.syscall event] = some rows ∧
      QuietWordIntervals.openings source.sail.memory (2^45)
        (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream image source [.syscall event] rows))
        ⟨131072,byteCount⟩ = [⟨131072,byteCount⟩] := by
  let rows : List MixedCompiledRow := [.syscall AccessFrontier.initial source.clock event]
  refine ⟨rows,?_,?_⟩
  · simp [rows,routeMixedRows?,emitMixedAccessStep?,step.replay]
    rfl
  · have original : MixedMemoryHistory.stream image source [.syscall event] rows =
        MixedMemoryHistory.cpu (.syscall AccessFrontier.initial source.clock event) := by
      have skip : event.rawCode ≠ SyscallKind.hintRead.code := by decide
      simp [rows,MixedMemoryHistory.stream,MixedMemoryHistory.batch,List.finRange_succ,HintReadTransfers.rowsAt?,skip]
    rw [original]
    native_decide

end SP1CleanTest.Alignment.Core.SparseWriteCapacity
