module

public import SP1Clean.Export.SpatialReadInstallation
public import SP1Clean.Export.NativeMixedEventCounter
import SP1Clean.Export.FixedImageCapacity
public import SP1Clean.Export.OrderedSnapshotCompilation
import SP1Clean.Export.OrderedSnapshotSources
import ToClean.Air.TableEvaluation

/-! # The event budget on the installed spatial READ witness

Replacing the Memory and WRITE roles preserves the physical program ROM. Its original
padded rows count precisely the same mixed events and add one counted declaration in
the final public table. The fixed-image height bounds the whole event channel.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Machine Semantics Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly Channels

/-- The complete public event ledger on this witness fits at the actual fixed ROM height,
and the counter's last physical occurrence debits the genuine event tape length. -/
structure EventLedger (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (w : EnsembleWitness (withEventCounter ctx)) : Prop where
  checked : CheckedLedger
    (w.interactionsWith (WeightedCounter.channel SP1Field (ProgramCounterInstallation.name (assembly ctx))))
    (FixedProgramProvider.Preprocessed.height (p := SP1Prime) ctx.image + 1)
  debit : (w.interactionsWith (WeightedCounter.channel SP1Field (ProgramCounterInstallation.name (assembly ctx)))).getLast? =
    some (WeightedCounter.occurrence (ProgramCounterInstallation.name (assembly ctx)) .pull (events.length : SP1Field))

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly install
  OrderedGaps.withSnapshots fundedWitness

/-- The same spatial witness counts every original event in the ROM and pays the entire counter channel. -/
theorem event_ledger (block extraRows : List (Table SP1Field)) (roles added) :
    let native := InstalledAssembly.nativeBounds preset
    let original := fundedWitness (ctx := ctx) execution native routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono native) routed data hint packets original
    let spatial := install ctx ordered block extraRows roles added
    let full : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    EventLedger ctx events full ∧ (spatial.Constraints → full.Constraints) := by
  intro native original ordered spatial full
  let first := NativeShard.programSlot ctx
  let final := programSlot ctx
  have originalAt := first.rows_lookup original
  change (original.tables.map Table.table)[6]? = some (first.table original).table at originalAt
  have spatialAt := final.rows_lookup spatial
  change (spatial.tables.map Table.table)[6]? = some (final.table spatial).table at spatialAt
  have retained := OrderedGaps.retained_arrays ctx (execution.1.1.mono native) routed data hint packets original 6 (by decide) (by decide)
  have copied := install_original ctx ordered block extraRows roles added 6 (by decide)
  have cells := Option.some.inj (spatialAt.symm.trans (copied.trans (retained.trans originalAt)))
  have same := Table.interactionsWith_eq_of_rows (final.table spatial) (first.table original) programChannel.toRaw cells
    (by rw [final.table_component spatial,first.table_component original])
  let weights := ProgramCounterInstallation.weights (assembly ctx) ctx.image final spatial
  have weight : weights.sum = (events.length : SP1Field) := by
    have old := fundedWitness_event_weight (ctx := ctx) execution native routed data hint packets prepared
    change (ProgramCounterInstallation.weights _ _ first original).sum = _ at old
    rw [ProgramCounterInstallation.weights_eq] at old
    rw [show weights = _ from ProgramCounterInstallation.weights_eq (assembly ctx) ctx.image final spatial,same,old]
  have ledger := ProgramCounterInstallation.own_ledger (assembly ctx) ctx.image final spatial ctx.limits.events
  let counter := WeightedCounter.channel SP1Field (ProgramCounterInstallation.name (assembly ctx))
  change full.interactionsWith counter = weights.map _ ++ [_] at ledger
  have count : (full.interactionsWith counter).length =
      FixedProgramProvider.Preprocessed.height (p := SP1Prime) ctx.image + 1 := by
    rw [ledger,List.length_append,List.length_map,show weights.length = _ from ProgramCounterInstallation.weights_length ..]
    rfl
  have boundary : ctx.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
  have actual := execution.1.1.fixed_image_capacity
  have budget : max (ctx.limits.boundaryBytes - 124) 32 ≤ 2^29 := max_le (by omega) (by decide)
  have fixed := actual.1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ((Nat.clog_le_iff_le_pow (by decide)).mpr budget))
  have small := (Nat.add_le_add_right fixed 1).trans_lt (by decide : 2^29 + 1 < SP1Prime)
  refine ⟨⟨CheckedLedger.of_size_lt count small (ProgramCounterInstallation.compile_counter_balance _ _ _ _ _),?_⟩,?_⟩
  · rw [ledger,List.getLast?_concat,weight]
  · intro checked
    apply ProgramCounterInstallation.compile_constraints _ _ _ _ _ (spatial_lookupFree ctx) checked
    change weights.sum.val ≤ ctx.limits.events
    rw [weight,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans execution.1.1.work.1

end SP1Clean.Export.NativeShard.SpatialReads
