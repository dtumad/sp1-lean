module

import SP1Clean.Export.NativeSyscallReplay
public import SP1Clean.Export.NativeWriteHookReplay

/-! # Complete architectural WRITE transitions on the reconstructed physical CPU -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness NativeCore TimedGrounding HostHintReadCPU WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] WriteSourceRegistry.withSources preprocessing assembly SnapshotMemoryEnsemble.inventory
  OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

/-- The concrete receipt, real ECALL registers and real host at the incoming cut determine
the semantic WRITE event and its successor on the same trajectory. Every RAM cell is framed. -/
theorem SailWrites.cpu_step {valid : image.Valid} {c : GroundingCarrier (cpuBoundary w)} {ds : List (Dispatch SP1Field)}
    {paths : MemoryPaths} {position : Fin ds.length → Fin c.ordered.length} (writes : SailWrites w valid c ds paths position)
    (h : ReplayInputs w) (k : Fin ds.length) (earlier : PrefixSteps c valid (position k).val) :
    let i := position k
    let cpu := c.ordered[i.val]
    let facts := eventFacts (cpuBoundary w).data (cpuWords w) cpu
    LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline facts.statePull →
    (∀ mp ∈ facts.memPulls, MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
      LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value) →
    ∃ current bytes next, c.pairedTrajectory valid i.val = some current ∧ c.pairedTrajectory valid (i.val+1) = some next ∧
      paths.writeBytes? image source ds[k.val] = some bytes ∧ ds[k.val].route.Effect current.host bytes next.host ∧
      ExecutionStep (FormalModel.Shard.policy SP1Prime image) (image.toGuestProgram valid) current cpu.event next ∧
      ∀ cell : RamCell, locContent next.sail (.ram cell) = locContent current.sail (.ram cell) := by
  intro i cpu facts pull currency
  let d := ds[k.val]
  let policy := FormalModel.Shard.policy SP1Prime image
  obtain ⟨current,bytes,host,before,_,read,effect,executed⟩ := writes.execute k earlier
  obtain ⟨_,row,ordered,code,descriptor,address,result⟩ := writes.atCall k
  have atRow : cpu = .syscall row := ordered
  have original (mp) (member : mp ∈ (syscallRowFacts row).memPulls) :
      MemoryMsg.isU64 mp.1 ∧ MemoryMsg.ClkBound mp.1 ∧
        LocalValueAt (c.trajectory valid) source.sail.realize c.timeline (MemoryMsg.locOf mp.1) mp.2 mp.1.value := by
    apply currency mp
    apply List.mem_append_left
    rw [atRow]; exact member
  have truth : LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (syscallRowFacts row).statePull := by
    change LocalStateTruth (image.toGuestProgram valid) (c.trajectory valid) c.timeline (cpu.facts (cpuBoundary w).data).statePull at pull
    rw [atRow] at pull
    exact pull
  have cut := native_syscall_replay h valid c i row ordered before truth original
  let execution : HostExecution := ⟨.write,d.request.header.descriptor.toBitVec64,d.request.header.address.toBitVec64,
    SyscallKind.write.code,⟨host,none⟩⟩
  have fixed : Word.toBitVec64 (#v[2,0,0,0] : Word SP1Field) = SyscallKind.write.code := by decide
  have ran : current.host.run policy (.ofSail current.sail) = some execution := by
    apply (HostState.run_eq_some_iff ..).mpr
    exact ⟨cut.running,cut.registers.1.trans (congrArg some ((congrArg Word.toBitVec64 code).trans fixed)),
      cut.registers.2.1.trans (congrArg some (congrArg Word.toBitVec64 descriptor)),
      cut.registers.2.2.trans (congrArg some (congrArg Word.toBitVec64 address)),rfl,executed⟩
  have out : execution.result = Word.toBitVec64 (HostCallChip.message row).result := by rw [result,code]; exact fixed.symm
  obtain ⟨successor,step⟩ := cut.step ran out
  exact ⟨current,bytes,_,before,successor,read,effect,step,fun _ => rfl⟩

end SP1Clean.Export.WriteObservationAssembly
