import SP1ToMathlib.ListFilterMap
import SP1Clean.Export.SpatialReadLedgerRegistry
import SP1Clean.Export.SpatialReadCharges
import SP1Clean.Export.CumulativeCompilation
import ToClean.Air.TableLedgerSlices

/-! # Byte ledgers after installing the spatial resource counters

Both accounting decorations preserve the entire reader suffix. The three resource
tables have no Byte occurrences, and the verifier retains its original header reads.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard WriteObservationAssembly

private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
private abbrev finish (ctx : InstalledAssembly.Context) := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

private theorem byte_pre (ctx : InstalledAssembly.Context) :
    byte ∈ (preprocessing ctx.image ctx.source ctx.target (finish ctx)).channels := by
  let seen := preprocessing ctx.image ctx.source ctx.target (finish ctx)
  let span : TableSlot seen.tables WriteBuffer.spanComponent := slot ctx.image ctx.source ctx.target (finish ctx) 3
  exact seen.tables_channels _ (span.component_eq ▸ List.getElem_mem span.index.isLt)
    (show byte ∈ WriteBuffer.spanComponent.circuit.channels from List.mem_cons_self)

/-- Byte remains a registered original channel on the spatial layout. -/
theorem spatial_byte_registered (ctx : InstalledAssembly.Context) : byte ∈ (assembly ctx).channels := by
  have old : byte ∈ (NativeShard.assembly ctx).channels :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (byte_pre ctx)))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

/-- Both resource installations and all endpoint checkers preserve the original verifier's Byte ledger. -/
theorem spatial_verifier_byte_values (ctx : InstalledAssembly.Context) (env : Environment F) :
    (withCumulativeResources ctx).verifierOperations.interactionValuesWith byte env =
      (WriteSourceRegistry.base ctx.image ctx.source ctx.target (finish ctx)).verifierOperations.interactionValuesWith byte env :=
  public_verifier_values ctx byte env (byte_pre ctx) (ne_of_apply_ne RawChannel.name (by decide))
    (ne_of_apply_ne RawChannel.name (by decide))

/-- On the full spatial inventory, every Byte verifier occurrence is a genuine header
request for a released key, including both endpoints' clock and program-counter limbs. -/
theorem verifier_byte_reads {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx))
    (limbs : w.publicInput.LimbBounds) : WriteByteConsumers.Reads (w.verifierInteractionsWith byte) := by
  intro i seen
  change i ∈ (withCumulativeResources ctx).verifierOperations.interactionValuesWith byte w.data.publicEnvironment at seen
  rw [spatial_verifier_byte_values] at seen
  have checked := WritePublicByteDemand.supervisor_readers ctx.image ctx.source ctx.target (finish ctx) w.data
    (w.data_getPublicInput ▸ limbs) i seen
  exact ⟨checked.1,fun _ => checked.2.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly

/-- The event and read counters preserve every suffix of the Byte ledger, including
the dispatcher decoration at its actual index. -/
theorem resource_byte_tail (ctx : InstalledAssembly.Context) (w : EnsembleWitness (assembly ctx)) (start : ℕ) :
    let event : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) w ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes
    (full.tables.drop start).flatMap (·.interactionsWith byte) = (w.tables.drop start).flatMap (·.interactionsWith byte) := by
  intro event full
  have old := spatial_byte_registered ctx
  have prior : byte ∈ (withEventCounter ctx).channels := List.mem_cons_of_mem _ old
  trans (event.tables.drop start).flatMap (·.interactionsWith byte)
  · apply List.flatMap_drop_eq_of_map_eq_append (Table.interactionsWith · byte) start
    · dsimp only [full,CumulativeInstallation.compile]
      rw [Ensemble.AppendedTables.extend_tableLedgers,(CumulativeInstallation.retained _ _).symm.tableLedgers _ byte prior]
    · change (CumulativeInstallation.suffix _ _ event _).flatMap (·.interactionsWith byte) = []
      apply List.flatMap_eq_nil_iff.mpr
      intro t used
      apply t.interactionsWith_nil_of_channel_not_mem
      apply CumulativeInstallation.suffix_silent _ byte prior t.component
      exact List.mem_map_of_mem (f := Table.component) used
  · apply List.flatMap_drop_eq_of_map_eq_append (Table.interactionsWith · byte) start
    · dsimp only [event,ProgramCounterInstallation.compile]
      rw [Ensemble.AppendedTables.extend_tableLedgers]
      change ((ProgramCounterInstallation.decoration _ _ _).symm.transport w).tables.map _ ++ _ = _
      rw [(ProgramCounterInstallation.decoration _ _ _).symm.tableLedgers _ byte old]
    · change (WeightedCounter.table _ _ _ _).interactionsWith byte ++ [] = []
      rw [List.append_nil]
      apply Table.interactionsWith_nil_of_channel_not_mem
      change byte ∉ [WeightedCounter.channel F (ProgramCounterInstallation.name (assembly ctx))]
      intro used
      have eq := List.mem_singleton.mp used
      have already : ProgramCounterInstallation.name (assembly ctx) ∈ (assembly ctx).channels.map (·.name) :=
        List.mem_map_of_mem (f := RawChannel.name) (eq ▸ old)
      exact VerifierChannel.freshName_not_mem _ _ (List.mem_append_left _ already)

end SP1Clean.Export.NativeShard.SpatialReads
