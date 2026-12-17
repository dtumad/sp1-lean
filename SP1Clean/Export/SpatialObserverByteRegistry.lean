module

import SP1ToMathlib.ListFilterMap
import SP1Clean.Export.SpatialReadLedgerRegistry
public import SP1Clean.Export.SpatialReadCharges
public import SP1Clean.Export.CumulativeCompilation
import ToClean.Air.TableLedgerSlices

/-! # Byte ledgers after installing the spatial resource counters

Both accounting decorations preserve the entire reader suffix. The three resource
tables have no Byte occurrences, and the verifier retains its original header reads.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteObservationAssembly

private theorem byte_pre (ctx : InstalledAssembly.Context) :
    Channels.byteChannel.toRaw ∈ (preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels := by
  let seen := preprocessing ctx.image ctx.source ctx.target ctx.rebasedHintQueue
  let span : TableSlot seen.tables WriteBuffer.spanComponent := slot ctx.image ctx.source ctx.target ctx.rebasedHintQueue 3
  exact seen.tables_channels _ (span.component_eq ▸ List.getElem_mem span.index.isLt)
    (show Channels.byteChannel.toRaw ∈ WriteBuffer.spanComponent.circuit.channels from List.mem_cons_self)

/-- Byte remains a registered original channel on the spatial layout. -/
theorem spatial_byte_registered (ctx : InstalledAssembly.Context) : Channels.byteChannel.toRaw ∈ (assembly ctx).channels := by
  have old : Channels.byteChannel.toRaw ∈ (NativeShard.assembly ctx).channels :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (byte_pre ctx)))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

/-- Both resource installations and all endpoint checkers preserve the original verifier's Byte ledger. -/
theorem spatial_verifier_byte_values (ctx : InstalledAssembly.Context) (env : Environment SP1Field) :
    (withCumulativeResources ctx).verifierOperations.interactionValuesWith Channels.byteChannel.toRaw env =
      (WriteSourceRegistry.base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).verifierOperations.interactionValuesWith Channels.byteChannel.toRaw env :=
  public_verifier_values ctx Channels.byteChannel.toRaw env (byte_pre ctx) (ne_of_apply_ne RawChannel.name (by decide))
    (ne_of_apply_ne RawChannel.name (by decide))

/-- On the full spatial inventory, every Byte verifier occurrence is a genuine header
request for a released key, including both endpoints' clock and program-counter limbs. -/
theorem verifier_byte_reads {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx))
    (limbs : w.publicInput.LimbBounds) : WriteByteConsumers.Reads (w.verifierInteractionsWith Channels.byteChannel.toRaw) := by
  intro i seen
  change i ∈ (withCumulativeResources ctx).verifierOperations.interactionValuesWith Channels.byteChannel.toRaw w.data.publicEnvironment at seen
  rw [spatial_verifier_byte_values] at seen
  have checked := WritePublicByteDemand.supervisor_readers ctx.image ctx.source ctx.target ctx.rebasedHintQueue w.data
    (w.data_getPublicInput ▸ limbs) i seen
  exact ⟨checked.1,fun _ => checked.2.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly

/-- The event and read counters preserve every suffix of the Byte ledger, including
the dispatcher decoration at its actual index. -/
theorem resource_byte_tail (ctx : InstalledAssembly.Context) (w : EnsembleWitness (assembly ctx)) (start : ℕ) :
    let event : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) w ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    (full.tables.drop start).flatMap (·.interactionsWith Channels.byteChannel.toRaw) = (w.tables.drop start).flatMap (·.interactionsWith Channels.byteChannel.toRaw) := by
  intro event full
  have old := spatial_byte_registered ctx
  have prior : Channels.byteChannel.toRaw ∈ (withEventCounter ctx).channels := List.mem_cons_of_mem _ old
  trans (event.tables.drop start).flatMap (·.interactionsWith Channels.byteChannel.toRaw)
  · apply List.flatMap_drop_eq_of_map_eq_append (Table.interactionsWith · Channels.byteChannel.toRaw) start
    · dsimp only [full,CumulativeInstallation.compile]
      rw [Ensemble.AppendedTables.extend_tableLedgers,(CumulativeInstallation.retained _ _).symm.tableLedgers _ Channels.byteChannel.toRaw prior]
    · change (CumulativeInstallation.suffix _ _ event _).flatMap (·.interactionsWith Channels.byteChannel.toRaw) = []
      apply List.flatMap_eq_nil_iff.mpr
      intro t used
      apply t.interactionsWith_nil_of_channel_not_mem
      apply CumulativeInstallation.suffix_silent _ Channels.byteChannel.toRaw prior t.component
      exact List.mem_map_of_mem (f := Table.component) used
  · apply List.flatMap_drop_eq_of_map_eq_append (Table.interactionsWith · Channels.byteChannel.toRaw) start
    · dsimp only [event,ProgramCounterInstallation.compile]
      rw [Ensemble.AppendedTables.extend_tableLedgers]
      change ((ProgramCounterInstallation.decoration _ _ _).symm.transport w).tables.map _ ++ _ = _
      rw [(ProgramCounterInstallation.decoration _ _ _).symm.tableLedgers _ Channels.byteChannel.toRaw old]
    · change (WeightedCounter.table _ _ _ _).interactionsWith Channels.byteChannel.toRaw ++ [] = []
      rw [List.append_nil]
      apply Table.interactionsWith_nil_of_channel_not_mem
      change Channels.byteChannel.toRaw ∉ [WeightedCounter.channel SP1Field (ProgramCounterInstallation.name (assembly ctx))]
      intro used
      have eq := List.mem_singleton.mp used
      have already : ProgramCounterInstallation.name (assembly ctx) ∈ (assembly ctx).channels.map (·.name) :=
        List.mem_map_of_mem (f := RawChannel.name) (eq ▸ old)
      exact VerifierChannel.freshName_not_mem _ _ (List.mem_append_left _ already)

end SP1Clean.Export.NativeShard.SpatialReads
