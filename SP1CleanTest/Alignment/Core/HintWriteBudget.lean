module

meta import SP1Clean.Export.SpatialHostResourceSoundness
meta import SP1Clean.Semantics.Execution.ClockDeterminacy
public import SP1Clean.Export.SpatialHostResourceSoundness
import SP1Clean.Semantics.Execution.ClockDeterminacy

/-! # Padded HINT_READ public write ceilings at zero and nonmultiples of eight

The first genuine call transfers an empty hint. The other transfers eight supplied
bytes and the mandatory final word. Raw spatial acceptance for the given endpoints
therefore requires at least eight or sixteen public bytes respectively, at any heights.
-/

public section

open Clean

namespace SP1CleanTest.Alignment.HintWriteBudget
open SP1Clean SP1Clean.Semantics SP1Clean.Machine FormalModel.Shard
open SP1Clean.Export LeanRV64D

def image : ProgramImage := ⟨[(65536, 0x73)], 65536, []⟩
private def payload (empty : Bool) : Bytes := if empty then [] else [1,2,3,4,5,6,7,8]
def source (empty : Bool) : ExecutionSnapshot where
  sail := {
    registers := (((configuredState 65536).regs.insert .x5 241).insert .x10 70000).insert .x11 (BitVec.ofNat 64 (payload empty).length)
    memory := ⟨[(65536, 0x73)]⟩ }
  host := { io.hints := [payload empty] }
  clock := 9
private def execution (empty : Bool) : HostExecution :=
  ⟨.hintRead, 70000, BitVec.ofNat 64 (payload empty).length, 241,
    ⟨{ (source empty).host with io.hints := [] }, some ⟨70000, hintWriteBytes (payload empty)⟩⟩⟩
def target (empty : Bool) : ExecutionSnapshot :=
  ⟨(execution empty).applySnapshot (source empty).sail 65536,(execution empty).effect.state,(source empty).clock + 264⟩
private def event (empty : Bool) : ExecutionEvent := .syscall ((execution empty).toEvent (source empty).clock 65536)

private theorem ran (empty : Bool) : ExecutionPath (policy SP1Prime image) image.program (source empty).realize [event empty] (target empty).realize := by
  apply ExecutionPath.cons _ (ExecutionPath.nil _)
  apply ExecutionSnapshot.hostStep?_sound rfl
  have pc : (source empty).sail.registers.get? .PC = some 65536 := by cases empty <;> native_decide
  have fetched : image.program.fetchWord 65536 = some ECALL_ENC := by native_decide
  have executed : (source empty).host.run (policy SP1Prime image) (source empty).sail.readContext = some (execution empty) := by cases empty <;> native_decide
  simp only [ExecutionSnapshot.hostStep?,pc,bind,Option.bind_some,fetched,↓reduceIte,executed]
  rfl

private theorem cost (empty : Bool) : executionResources (policy SP1Prime image) image.program (source empty).realize [event empty] .writeBytes =
    if empty then 8 else 16 := by
  rw [HintReadDemand.writeBytes (ran empty)]
  cases empty <;> decide +kernel

/-- Both real tapes exceed precisely the public ceilings below their mandatory transfer
size. The conclusion covers every choice of header and table heights. -/
theorem raw_rejects (empty : Bool) (limits : ResourceLimits) (commitments : CommitmentStatement)
    (small : limits.writeBytes < if empty then 8 else 16) (header : SP1PublicIO (ZMod SP1Prime)) (heights : List ℕ) :
    let ctx : InstalledAssembly.Context := ⟨image,source empty,target empty,commitments,limits⟩
    ¬(NativeShard.SpatialReads.HostResources.assembly ctx).Statement .logUp header heights := by
  intro ctx accepts
  obtain ⟨events,facts,_,_,within⟩ := NativeShard.SpatialReads.HostResources.soundness ctx accepts
  have same := (facts.executes.2.deterministic_of_final_clock (ran empty) rfl).1
  rw [same] at within
  change executionResources (policy SP1Prime image) image.program (source empty).realize [event empty] .writeBytes ≤ limits.writeBytes at within
  exact (Nat.not_lt_of_ge ((cost empty) ▸ within)) small

end SP1CleanTest.Alignment.HintWriteBudget
