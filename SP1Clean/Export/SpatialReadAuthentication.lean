module

import SP1Clean.Export.SpatialGapExclusion
public import SP1Clean.Export.SpatialWriteTape
import SP1Clean.Export.WriteQuietReplay

/-! # Physical read receipts on one realized spatial memory history

The complete version ledger has exactly the original temporal publications and the
quiet openings. A real probe obtains its whole version from one of these sources.
Its signed read receipt therefore identifies the word at the requested key and clock
on the same replay used throughout the host tape.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Semantics.HintQueue Soundness WriteProbe WriteObservationAssembly WriteEffects

variable (ctx : InstalledAssembly.Context)

private theorem version_ledger (w : EnsembleWitness (withCumulativeResources ctx)) :
    w.interactionsWith versionChannel.toRaw = (observed (hostObserver ctx w)).interactionsWith versionChannel.toRaw ++
      ((openingSlot ctx).table w).interactionsWith versionChannel.toRaw := by
  let final := ctx.rebasedHintQueue
  have reg := protocol_installed ctx.image ctx.source ctx.target final versionChannel.toRaw List.mem_cons_self
  have old : versionChannel.toRaw ∈ (observer ctx).channels := List.mem_append_left _ reg
  have preprocessing := observed_ledger (hostObserver ctx w) versionChannel.toRaw reg (of_decide_eq_true rfl)
  have observer := observer_ledger ctx (projectNative ctx w) versionChannel.toRaw old (ne_of_apply_ne RawChannel.name (by decide))
  exact (projectNative_with_opening ctx w versionChannel.toRaw (endpoint_version_registered ctx)).trans
    (congrArg (· ++ ((openingSlot ctx).table w).interactionsWith versionChannel.toRaw) (preprocessing.trans observer).symm)

/-- A unit version requested on the projected physical probe ledger serves reads on
the shared memory history, whether the matched occurrence is temporal or spatial. -/
theorem version_serves_replay (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) {paths : MemoryPaths}
    (replay : RealizedMemoryReplay (hostObserver ctx w) paths) (v : Version SP1Field)
    (pulled : versionChannel.pulledValue v ∈ (observed (hostObserver ctx w)).interactionsWith versionChannel.toRaw) :
    v.Serves (paths.Reads ctx.source) := by
  have reg := endpoint_version_registered ctx
  have signed : w.BalancedChannel versionChannel.toRaw := EnsembleWitness.balancedChannels_of_balanced fit balance _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ reg)))))
  have ledger := version_ledger ctx w
  obtain ⟨i,member,payload,push⟩ := signed.exists_push_of_pull (versionChannel.pulledValue v)
    (ledger ▸ List.mem_append_left _ pulled) ⟨rfl,rfl⟩
  rw [ledger,List.mem_append] at member
  rcases member with point | quiet
  · obtain ⟨localOK,localFit,funded⟩ := host_observer_funded ctx w checked fit balance
    let obs := hostObserver ctx w
    have original := point_version_origin (observed obs) ((observed_constraints obs).mp localOK)
      (observed_effect_balance obs localFit funded _ readback_registered (of_decide_eq_true rfl)) i point push
    obtain ⟨value,actual,meaning⟩ := original
    have same : value = v := ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp (actual.symm.trans payload))
    exact same ▸ replay.point_version meaning
  · obtain ⟨row,found,active,rfl⟩ := opening_version_origin w checked i quiet push.1
    have same : (openingInput row).1.1.version = v := ProvableType.toElements_inj_iff.mp (Vector.toArray_inj.mp payload)
    exact same ▸ opening_serves_replay ctx w checked fit balance row found active replay

/-- Every physical read receipt of the observer returns its exact word from one
realized history of the accepted witness. -/
theorem authentic_receipts (w : EnsembleWitness (withCumulativeResources ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp) {paths : MemoryPaths}
    (replay : RealizedMemoryReplay (hostObserver ctx w) paths) : ReceiptsAuthentic (hostObserver ctx w) paths := by
  let obs := hostObserver ctx w
  let final := ctx.rebasedHintQueue
  have reg := protocol_installed ctx.image ctx.source ctx.target final (readChannel (p := SP1Prime)).toRaw
    (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨ok,room,funded⟩ := host_observer_funded ctx w checked fit balance
  intro r receipt
  have fromProbe := observed_ledger obs readChannel.toRaw reg (of_decide_eq_true rfl)
  exact read_of_version_service (observed obs) ((observed_constraints obs).mp ok) (paths.Reads ctx.source)
    (version_serves_replay ctx w checked fit balance replay)
    (observed_effect_balance obs room funded _ reg (of_decide_eq_true rfl)) r (fromProbe.symm ▸ receipt)

/-- Raw spatial acceptance yields a single CPU memory history for every WRITE input
and the stdout, stderr and public-values bytes of the complete chronological tape. -/
theorem realized_write_tape_of_statement {header : SP1PublicIO SP1Field} {heights : List ℕ}
    (accepted : (withCumulativeResources ctx).Statement .logUp header heights) :
    ∃ (w : EnsembleWitness (withCumulativeResources ctx)) (paths : MemoryPaths),
      w.publicInput = header ∧ w.heights = heights ∧ w.Constraints ∧ w.InteractionsFit .logUp ∧
      w.Balanced .logUp ∧ RealizedMemoryReplay (hostObserver ctx w) paths ∧ ReceiptsAuthentic (hostObserver ctx w) paths ∧
      ∃! store, PersistentQueue (hostObserver ctx w) store ∧ ∃ rows, ObservedWriteTape (hostObserver ctx w) store rows ∧
        (∀ d ∈ rows, RealizedWriteInput paths ctx.image ctx.source ctx.target store d) ∧
        let streams := WriteStreams.fromEndpoints ctx.source.host ctx.target.host
        paths.output? ctx.image ctx.source .stdout rows = some streams.stdout ∧
          paths.output? ctx.image ctx.source .stderr rows = some streams.stderr ∧
          paths.output? ctx.image ctx.source .publicValues rows = some streams.publicOutput := by
  obtain ⟨size,w,headerEq,shape,checked,raw⟩ := accepted
  have fit := w.interactionsFit_of_heights (shape ▸ size)
  obtain ⟨_,paths,replay⟩ := cpu_memory_replay ctx w checked fit raw
  have receipts := authentic_receipts ctx w checked fit raw replay
  exact ⟨w,paths,headerEq,shape,checked,fit,raw,replay,receipts,realized_write_tape_of_receipts ctx w checked fit raw paths receipts⟩

end SP1Clean.Export.NativeShard.SpatialReads
