module

import SP1Clean.Export.WriteReplayChannels
public import SP1Clean.Export.WriteAllocationStoreUnique
import SP1Clean.Soundness.HostQueueCallProjection
import SP1Clean.Export.WriteObservationByte

/-! # Local contracts of all original host receivers under the complete native ledger -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Soundness WriteSourceRegistry HostHintQueue
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : State SP1Field}

/-- The original receiver and word tables underneath the native WRITE installation. -/
abbrev nativeHost (w : EnsembleWitness (assembly image source target final)) := hostWitness (supervisor (observed w))

private theorem record_in_assembly (w : EnsembleWitness (assembly image source target final))
    (channel : RawChannel SP1Field)
    (which : channel = nodeChannel.toRaw ∨ channel = wordChannel.toRaw) :
    (nativeHost w).interactionsWith channel ⊆ w.interactionsWith channel := by
  let old := supervisor (observed w)
  have seen := observed_ledger w channel (immutable_registered channel which) (by rcases which with rfl | rfl <;> decide)
  intro item mem
  rw [← seen]
  change item ∈ (hostWitness old).interactionsWith channel at mem
  rcases which with rfl | rfl
  · rw [host_protocol_ledger old _ (by simp)] at mem
    rw [hintNode_ledger]
    exact List.mem_append_left _ mem
  · rw [host_protocol_ledger old _ (by simp)] at mem
    rw [hintWord_ledger]
    exact List.mem_append_left _ mem

/-- Every genuine immutable record read by the original host (including HINT_LEN,
HINT_READ and HINT_READ word transfers) binds to the same persistent store as all WRITE
allocations, regardless of whether the individual record was fixed or produced at runtime. -/
theorem native_host_reads {w : EnsembleWitness (native image source target)} (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : HintQueue.Store} (stored : PersistentQueue w store) :
    (∀ n, nodeChannel.pulledValue n ∈ (nativeHost w).interactionsWith nodeChannel.toRaw → n.Valid ∧ n.Binds store) ∧
    (∀ r, wordChannel.pulledValue r ∈ (nativeHost w).interactionsWith wordChannel.toRaw → r.Valid ∧ r.Binds store) := by
  obtain ⟨ns,ws⟩ := assembled_hint_read_origins w checked fit raw
  constructor
  · intro n found
    obtain ⟨valid,origin⟩ := ns n (record_in_assembly w _ (Or.inl rfl) found)
    refine ⟨valid,?_⟩
    rcases origin with initial | fresh
    · exact initial.2.2.extend stored.extension
    obtain ⟨input,live,_,rfl⟩ := fresh.enabled
    exact stored.nodes input live
  · intro r found
    obtain ⟨valid,origin⟩ := ws r (record_in_assembly w _ (Or.inr rfl) found)
    refine ⟨valid,?_⟩
    rcases origin with initial | fresh
    · exact initial.2.2.extend stored.extension
    obtain ⟨input,live,_,rfl⟩ := fresh.enabled
    exact stored.words input live

/-- The full Byte producer serves all original host lookups, including those in the
ordinary control receivers. No standalone Byte balance on the projected prefix is needed. -/
theorem native_host_bytes (w : EnsembleWitness (assembly image source target final)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    ∀ t ∈ (nativeHost w).tables, t.ChannelGuarantees byteChannel.toRaw := by
  let old := supervisor (observed w)
  have ledger := host_core_ledger old byteChannel.toRaw (by simp [LocalCore.baseEnsemble,sp1Ensemble_channels])
  intro t mt
  rw [t.channelGuarantees_iff_forall]
  intro i mi
  apply supervisor_byte_interaction (observed w) ((observed_constraints w).mp checked) (observed_byte_balance w fit raw) i _ _
  exact ledger ▸ EnsembleWitness.mem_interactionsWith.mpr (Or.inr ⟨t,mt,mi⟩)

/-- All guarded HINT_READ and HINT_LEN rows satisfy their handler contracts from the
actual native Byte and immutable record sources. -/
theorem native_host_queue_specs {w : EnsembleWitness (native image source target)} (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : HintQueue.Store} (stored : PersistentQueue w store) :
    ∀ t ∈ HostHintReadLocal.queueTables (nativeHost w), t.Spec := by
  let host := nativeHost w
  have h := supervisor_constraints _ ((observed_constraints w).mp checked)
  have localOK := HostHintQueueBoundary.projected_constraints _ (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints _ h))
  obtain ⟨ns,ws⟩ := native_host_reads checked fit raw stored
  have nodes := host.channelGuarantees_of_authenticated_pulls nodeChannel (fun n m => (ns n m).1)
  have words := host.channelGuarantees_of_authenticated_pulls wordChannel (fun r m => (ws r m).1)
  exact HostHintReadLocal.queue_specs_of_guarantees host localOK
    (native_host_bytes w checked fit raw _ (HostHintReadLocal.handlerTable_mem host))
    (words.2 _ (HostHintReadLocal.handlerTable_mem host))
    (fun t m => nodes.2 t (HostHintReadLocal.queueTables_mem host t m))

end SP1Clean.Export.WriteObservationAssembly
