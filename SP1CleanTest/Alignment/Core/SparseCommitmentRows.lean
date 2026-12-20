module

public import SP1Clean.Semantics.Execution.CommitmentStatement
meta import SP1Clean.Export.SparseNativeCells
meta import SP1CleanTest.Alignment.Core.SparseQueueRows
import SP1Clean.Export.SparseNativeCells
import SP1CleanTest.Alignment.Core.SparseQueueRows

/-! # Declaration multiplicities from repeated public and deferred calls -/

public section

open Clean

namespace SP1CleanTest.Alignment.Core.SparseCommitmentRows
open Circuit Air.Flat SP1Clean SP1Clean.Semantics SP1Clean.Machine SP1Clean.TraceGen SP1Clean.Export LeanRV64D

private def statement : CommitmentStatement :=
  ⟨Vector.replicate 8 0x12345678,Vector.replicate 8 160,true,true⟩

private def image : ProgramImage where
  entry := 65536
  rom := [(65536,0x73),(65540,0x01000293),(65544,0x73),(65548,0x01a00293),
    (65552,0x00500513),(65556,0x0a000593),(65560,0x73)]
  image := []

private def source : ExecutionSnapshot :=
  { SparseQueueRows.source with sail := {
      registers := (((SP1Clean.Semantics.configuredState 65536).regs.insert .x5 16).insert .x10 2).insert .x11 0x12345678
      memory := image.initialMemory } }

private def tape? : Option (ExecutionSnapshot × List ExecutionEvent) := do
  let policy := FormalModel.Shard.policy SP1Prime image
  let step (soFar : ExecutionSnapshot × List ExecutionEvent) (syscall : Bool) := do
    let (s,events) := soFar
    if syscall then
      let (next,call) ← s.hostStep? policy image.program
      return (next,.syscall call :: events)
    else
      let next ← s.nativeStep? policy image.program .ordinary
      return (next,.ordinary :: events)
  let (target,events) ← [true,false,true,false,false,false,true].foldlM step (source,[])
  return (target,events.reverse)

def counts? (claim : CommitmentStatement) : Option (List Nat) := do
  let (target,calls) ← tape?
  let ctx : InstalledAssembly.Context := ⟨image,source,target,claim,InstalledAssembly.fixedProviderPreset⟩
  match SparseTape.declarations? ctx calls (.empty _) with
  | none => none
  | some paid => some (paid.interactions.map (·.mult.val))

/-- Lane two has two public requests and lane five has one deferred request. Every
unused declaration is present in the fixed sixteen-site table. -/
example : counts? statement = some [0,0,2,0,0,0,0,0,0,0,0,0,0,1,0,0] := by native_decide

/-- A mismatched immutable word prevents funding its real deferred declaration. -/
example : counts? {statement with deferred := Vector.replicate 8 159} = none := by native_decide

end SP1CleanTest.Alignment.Core.SparseCommitmentRows
