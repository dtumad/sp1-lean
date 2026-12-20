module

public import SP1Clean.Export.WriteReachedPrefix
import SP1Clean.Export.WriteCpuVersions

/-! # Native WRITE observations on one chronological CPU reconstruction -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness NativeCore HostHintReadCPU WriteEffects
variable {image : ProgramImage} {source target : ExecutionSnapshot}

/-- Raw acceptance determines one persistent store, an exhaustive CPU carrier and the
strictly increasing positions of its observed WRITE dispatchers. The same source-rooted
Memory replay serves all prefixes, the complete endpoint transcripts and each reached WRITE. -/
theorem native_write_cpu_replay (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : DeclarationsOpen w) :
    ∃! store, PersistentQueue w store ∧ ∃ (valid : image.Valid) (c : GroundingCarrier (cpuBoundary w))
        (ds : List (Dispatch SP1Field)) (paths : MemoryPaths) (position : Fin ds.length → Fin c.ordered.length),
      ObservedWriteTape w store ds ∧ RealizedMemoryReplay w paths ∧ StrictMono position ∧
      (∀ n ≤ c.ordered.length, ∀ loc, loc.busAddress < 2^48 →
        paths.wordAt source loc (c.timeline.start n) = some (WriteObservationHistory.wordAt source.sail.memorySnapshot
          (c.ordered.map (eventFacts (cpuBoundary w).data (cpuWords w))) n loc).toBitVec64) ∧
      (∀ i, DispatchAt c (position i) ds[i.val] ∧ RealizedWriteInput paths image source target store ds[i.val] ∧
        (PrefixSteps c valid (position i).val → ∃ current bytes, c.pairedTrajectory valid (position i).val = some current ∧
          paths.writeBytes? image source ds[i.val] = some bytes ∧ ∀ effect,
            current.host.executeKind (FormalModel.Shard.policy SP1Prime image) (.ofSail current.sail) .write
                ds[i.val].request.header.descriptor.toBitVec64 ds[i.val].request.header.address.toBitVec64 = some effect ↔
              ∃ after, ds[i.val].route.Effect current.host bytes after ∧ effect = ⟨after,none⟩)) ∧
      let streams := WriteStreams.fromEndpoints source.host target.host
      paths.output? image source .stdout ds = some streams.stdout ∧ paths.output? image source .stderr ds = some streams.stderr ∧
        paths.output? image source .publicValues ds = some streams.publicOutput := by
  obtain ⟨store,⟨stored,ds,paths,tape,replay,observations,streams⟩,_⟩ := native_realized_write_tape w checked fit raw
  have h := native_replay_inputs w checked fit raw.effects
  have valid := (LocalCore.public_contract_of_byte (cpuCore w) h.cpu.sourceChecks h.cpu.verifierByte).2.1.1.1
  obtain ⟨c⟩ := h.grounding_carrier
  obtain ⟨position,increasing,order⟩ := tape.cpu_positions c
  refine ⟨store,⟨stored,valid,c,ds,paths,position,tape,replay,increasing,?_,?_,streams⟩,?_⟩
  · exact fun _ within => replay.wordAt_cpu_prefix h c within
  · intro i
    have live := List.getElem_mem (l := ds) i.isLt
    exact ⟨(order i).1,observations _ live,replay.sail_write_execution h (native_dispatch_read_coverage w checked fit raw.effects) (replay.receipts checked fit raw) c valid
      (tape.exhaustive.mem_iff.mp live) (order i).1⟩
  · intro other accepted
    obtain ⟨original,_,unique⟩ := native_persistent_queue_unique w checked fit raw.effects
    exact (unique other accepted.1).trans (unique store stored).symm

end SP1Clean.Export.WriteObservationAssembly
