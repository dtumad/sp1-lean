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

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Air.Flat Circuit Semantics Soundness TraceGen Machine FormalModel.Shard WriteSourceRegistry WriteObservationAssembly WriteProbe.AccessInventory

/-- The 23 suppliers are the only excluded rows. Every other physical slot and the
public verifier contribute their complete evaluated Byte requests to the funding tally. -/
theorem byte_readers_of_parts (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))
    (front : ∀ i : Fin 98, (i.val < 32 ∨ 55 ≤ i.val) →
      WriteByteConsumers.Reads ((originalTable ctx w i).interactionsWith Channels.byteChannel.toRaw))
    (rest : WriteByteConsumers.Reads (w.verifierInteractionsWith Channels.byteChannel.toRaw ++ (w.tables.drop 98).flatMap (·.interactionsWith Channels.byteChannel.toRaw))) :
    WriteByteConsumers.Reads (ByteFunding.readers ctx w) := by
  rw [ByteFunding.readers_parts]
  intro a member
  rcases List.mem_append.mp member with publicSite | physical
  · exact rest a (List.mem_append_left _ publicSite)
  rcases List.mem_append.mp physical with original | suffix
  · obtain ⟨t, listed, used⟩ := List.mem_flatMap.mp original
    rcases List.mem_append.mp listed with first | later
    · obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp first
      have lo : i < 32 := by rw [List.length_take] at h; omega
      exact front ⟨i, by omega⟩ (.inl lo) a (by simpa only [originalTable, List.getElem_take] using used)
    · obtain ⟨j, h, rfl⟩ := List.mem_iff_getElem.mp later
      have hi : 55 + j < 98 := by rw [List.length_take] at h; omega
      exact front ⟨55 + j, hi⟩ (.inr (Nat.le_add_right 55 j)) a
        (by simpa only [originalTable, List.getElem_take, List.getElem_drop] using used)
  · exact rest a (List.mem_append_right _ suffix)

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
