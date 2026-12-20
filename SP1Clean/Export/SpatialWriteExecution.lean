module

public import SP1Clean.Export.SpatialWriteTape
public import SP1Clean.Export.NativeWriteHookReplay

/-! # Host interpreter WRITE steps on the spatial CPU walk

The original event positions are reconstructed from signed HostCall and dispatcher
traffic. At every reached WRITE position, the same realized memory used by the transcript
serves the Sail x12 and RAM reads and the host interpreter performs its released effect.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness HostHintReadCPU WriteObservationAssembly

variable (ctx : InstalledAssembly.Context)

/-- The reconstructed CPU covers every WRITE exactly once. With the actual receipt values
identified, the interpreter accepts each reached step and produces the common host transcript. -/
theorem write_execution_of_receipts (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) (paths : MemoryPaths)
    (replay : RealizedMemoryReplay (hostObserver ctx w) paths) (authentic : ReceiptsAuthentic (hostObserver ctx w) paths) :
    let obs := hostObserver ctx w
    ∃! store, PersistentQueue obs store ∧ ∃ (valid : ctx.image.Valid) (c : GroundingCarrier (cpuBoundary obs))
      (rows : List (WriteEffects.Dispatch (ZMod SP1Prime))) (position : Fin rows.length → Fin c.ordered.length),
      ObservedWriteTape obs store rows ∧ SailWrites obs valid c rows paths position ∧
      let streams := WriteStreams.fromEndpoints ctx.source.host ctx.target.host
      paths.output? ctx.image ctx.source .stdout rows = some streams.stdout ∧
        paths.output? ctx.image ctx.source .stderr rows = some streams.stderr ∧
        paths.output? ctx.image ctx.source .publicValues rows = some streams.publicOutput := by
  obtain ⟨ok,room,internal⟩ := host_observer_funded ctx w checked fit raw
  obtain ⟨store,⟨persistent,rows,tape,inputs,streams⟩,_⟩ := realized_write_tape_of_receipts ctx w checked fit raw paths authentic
  have cpu := replay_inputs ctx w checked fit raw
  have valid := (LocalCore.public_contract_of_byte _ cpu.cpu.sourceChecks cpu.cpu.verifierByte).2.1.1.1
  obtain ⟨carrier⟩ := cpu.grounding_carrier
  obtain ⟨position,executed⟩ := tape.sail_writes ok room internal cpu replay authentic inputs carrier valid
  refine ⟨store,⟨persistent,valid,carrier,rows,position,tape,executed,streams⟩,?_⟩
  rintro other ⟨stored,_,_,otherRows,_,otherTape,_,_⟩
  obtain ⟨_,_,_,storeUnique⟩ := observed_write_tape ctx w checked fit raw
  exact (storeUnique other ⟨stored,otherRows,otherTape⟩).trans (storeUnique store ⟨persistent,rows,tape⟩).symm

end SP1Clean.Export.NativeShard.SpatialReads
