module

public import SP1Clean.Export.SpatialObserverByteReaders
public import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialBoundaryByteReaders
import SP1Clean.Export.SpatialOriginalByteReaders

/-! # Byte funding from the complete physical spatial inventory

Splitting at the provider window and the end of the original supervisor assigns every
reader to its actual generator. The verifier's public requests are part of that same demand.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Air.Flat Circuit Semantics Soundness TraceGen Machine FormalModel.Shard WriteSourceRegistry WriteObservationAssembly WriteProbe.AccessInventory

/-- The 23 suppliers are the only excluded rows. Every other physical slot and the
public verifier contribute their complete evaluated Byte requests to the funding tally. -/
theorem byte_readers_of_parts (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))
    (front : ∀ i : Fin 98, (i.val < 32 ∨ 55 ≤ i.val) →
      WriteByteConsumers.Reads ((originalTable ctx w i).interactionsWith Channels.byteChannel.toRaw))
    (rest : WriteByteConsumers.Reads (w.verifierInteractionsWith Channels.byteChannel.toRaw ++ (w.tables.drop 98).flatMap (·.interactionsWith Channels.byteChannel.toRaw))) :
    WriteByteConsumers.Reads (ByteFunding.readers ctx w) := by
  intro a member
  rcases List.mem_append.mp member with publicSite | tableSite
  · exact rest a (List.mem_append_left _ publicSite)
  obtain ⟨t,listed,used⟩ := List.mem_flatMap.mp tableSite
  rcases List.mem_append.mp listed with first | later
  · obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp first
    have lo : i < 32 := by rw [List.length_take] at h; omega
    exact front ⟨i,by omega⟩ (Or.inl lo) a (by simpa only [originalTable,List.getElem_take] using used)
  · obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp later
    simp only [List.getElem_drop] at used
    by_cases original : 55 + j < 98
    · exact front ⟨55+j,original⟩ (Or.inr (show 55 ≤ 55 + j by omega)) a used
    have k : 98 + (55 + j - 98) = 55 + j := by omega
    have inside : 55 + j - 98 < (w.tables.drop 98).length := by
      simp only [List.length_drop] at h ⊢
      omega
    apply rest a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem inside,?_⟩))
    simpa only [List.getElem_drop,k] using used

/-- The spatial construction determines the verifier and all 100 nonprovider tables before
the bank is funded. Each enabled site has a valid native key, and every demand is a pull. -/
theorem compiled_byte_readers {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) {original : Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    WriteByteConsumers.Reads (ByteFunding.readers ctx (accountReads full)) := by
  intro initial ordered spatial full
  apply byte_readers_of_parts
  · intro i outside
    by_cases boundary : i.val < 3 ∨ i.val = 5
    · exact compiled_boundary_byte_readers ctx (execution.1.1.mono bounds) routed data hint packets initial
        b.previous b.added cert.previous_roles cert.added_roles i boundary
    · exact compiled_original_byte_readers execution bounds routed data hint packets prepared
        b.previous b.added cert.previous_roles cert.added_roles i (by omega) (by omega) outside
  · exact compiled_observer_byte_reads execution bounds routed data hint packets prepared b cert

end SP1Clean.Export.NativeShard.SpatialReads
