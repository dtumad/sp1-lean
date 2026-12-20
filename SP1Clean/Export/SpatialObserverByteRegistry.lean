module

import SP1Clean.Export.SpatialReadLedgerRegistry
public import SP1Clean.Export.SpatialReadCharges
public import SP1Clean.Export.CumulativeCompilation

/-! # Byte ledgers after installing the spatial resource counters

Both accounting decorations preserve the entire reader suffix. The three resource
tables have no Byte occurrences, and the verifier retains its original header reads.
-/

public section

open Clean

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
  exact channel_of_native ctx (channel_of_preprocessing ctx (byte_pre ctx))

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
  exact (CumulativeInstallation.compile_tail _ (dispatchSlot ctx) event ctx.limits.readBytes _ prior start).trans
    (ProgramCounterInstallation.compile_tail _ _ (programSlot ctx) w ctx.limits.events _ old start)

end SP1Clean.Export.NativeShard.SpatialReads
