module

public import SP1Clean.Export.SpatialObserverByteRegistry
import SP1Clean.Export.SpatialRetainedObserverRows
import SP1Clean.Proofs.Completeness.WriteQuietByteCost
import SP1Clean.Export.WriteObservationByte
import SP1Clean.FormalModel.ShardHeader
import ToClean.Air.TableLedgerSlices

/-! # Byte reader provenance of the generated spatial observer

The replaced packet roles use the newly compiled point and quiet block. Every
retained observer role reads the original generated array at its old index. The
immutable declaration, quiet source and resource tables carry no Byte traffic.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly
open WriteProbe WriteProbe.AccessInventory

private theorem block_reads {ctx : InstalledAssembly.Context} (b : Block) {original : Source → Table SP1Field} {reg}
    (cert : b.Certified ctx original reg) : WriteByteConsumers.Reads (b.previous.flatMap (·.interactionsWith Channels.byteChannel.toRaw)) := by
  intro i used
  obtain ⟨t,seen,read⟩ := List.mem_flatMap.mp used
  have member : t.component ∈ tables ctx.source ctx.target := by
    have inside : t.component ∈ packetComponents := cert.previous_roles ▸ List.mem_map_of_mem seen
    exact List.mem_of_mem_take (show t.component ∈ (tables ctx.source ctx.target).take 5 from inside)
  have valid := cert.rows t (List.mem_append_left _ seen)
  apply WriteByteConsumers.of_table t _ valid.2 (observer_byte_direction t.component member) i read
  exact fun row present => observer_byte_requirements _ _ _ member _ (valid.1 row present)

private theorem extra_silent {ctx : InstalledAssembly.Context} (b : Block) {original : Source → Table SP1Field} {reg}
    (cert : b.Certified ctx original reg) : b.added.flatMap (·.interactionsWith Channels.byteChannel.toRaw) = [] := by
  have roles := cert.added_roles
  change [b.opening.component,b.fixed.component] = [_,_] at roles
  obtain ⟨opening,rest⟩ := List.cons.inj roles
  have fixed := (List.cons.inj rest).1
  have zero := QuietOpening.no_byte ctx.source.sail.memory b.opening opening
  have other : b.fixed.interactionsWith Channels.byteChannel.toRaw = [] := by
    apply b.fixed.interactionsWith_nil_of_channel_not_mem
    rw [fixed]
    change Channels.byteChannel.toRaw ∉ [(QuietOpening.source ctx.source.sail.memory).channel.toRaw]
    intro used
    exact (of_decide_eq_true rfl : (Channels.byteChannel (p := SP1Prime)).toRaw.arity ≠ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).channel.toRaw.arity)
      (congrArg RawChannel.arity (List.mem_singleton.mp used))
  simp only [Block.added,List.flatMap_cons,List.flatMap_nil,zero,other,List.nil_append]

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

attribute [local irreducible] OrderedGaps.assembly NativeShard.assembly SpatialReads.assembly
  OrderedGaps.withSnapshots fundedWitness WriteSourceRegistry.base WriteObservationAssembly.preprocessing

/-- Every physical Byte site after the supervisor comes from the five replacement roles or
a retained original observer. The 14 retained arrays cover dispatch and allocation. -/
theorem compiled_observer_byte_ledger (b : Block) {original : Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    (full.tables.drop (packetWindow ctx).start).flatMap (·.interactionsWith Channels.byteChannel.toRaw) =
      b.previous.flatMap (·.interactionsWith Channels.byteChannel.toRaw) ++
        (suffix.drop (packetWindow ctx).count).flatMap (·.interactionsWith Channels.byteChannel.toRaw) := by
  intro initial ordered spatial event full
  rw [show (full.tables.drop (packetWindow ctx).start).flatMap (·.interactionsWith Channels.byteChannel.toRaw) = _ from
    resource_byte_tail ctx spatial (packetWindow ctx).start]
  change ((spatial.tables.drop (packetWindow ctx).start).map (·.interactionsWith Channels.byteChannel.toRaw)).flatten = _
  rw [List.map_drop]
  dsimp only [spatial,install]
  rw [EnsembleWitness.ofTables_tables, withDerivedData_tableLedgers, ← List.map_drop,
    packet_tail ctx ordered b.previous b.added cert.previous_roles]
  change ((b.previous ++ ordered.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)) ++ b.added).flatMap
    (·.interactionsWith Channels.byteChannel.toRaw) = _
  rw [List.flatMap_append,List.flatMap_append,extra_silent b cert,List.append_nil]
  rw [show (ordered.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)).flatMap
    (·.interactionsWith Channels.byteChannel.toRaw) = _ from
    retained_observer_ledger execution bounds routed data hint packets prepared Channels.byteChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide))]

/-- The actual cumulative compiler retains genuine requests on all verifier sites and
every slot after the original 98. The provider counts can be computed from these reads
together with the compiled original clients, including all padding occurrences. -/
theorem compiled_observer_byte_reads (b : Block) {original : Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event : EnsembleWitness (withEventCounter ctx) := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    WriteByteConsumers.Reads (full.verifierInteractionsWith Channels.byteChannel.toRaw ++
      (full.tables.drop (packetWindow ctx).start).flatMap (·.interactionsWith Channels.byteChannel.toRaw)) := by
  intro initial ordered spatial event full i used
  rcases List.mem_append.mp used with publicRow | tableRow
  · have header : full.publicInput = ctx.header :=
      (CumulativeInstallation.compile_header _ _ event _).trans ((ProgramCounterInstallation.compile_publicInput _ _ _ spatial _).trans
        ((install_header ctx ordered _ _ _ _).trans ((OrderedGaps.withSnapshots_publicInput ctx _ _ _ _ _ initial).trans
        (fundedWitness_rows (ctx := ctx) execution bounds routed data hint packets prepared).1)))
    exact verifier_byte_reads full (header ▸ ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1) i publicRow
  · rw [show (full.tables.drop (packetWindow ctx).start).flatMap (·.interactionsWith Channels.byteChannel.toRaw) = _ from
      compiled_observer_byte_ledger execution bounds routed data hint packets prepared b cert] at tableRow
    rcases List.mem_append.mp tableRow with packet | old
    · exact block_reads b cert i packet
    · obtain ⟨t,member,read⟩ := List.mem_flatMap.mp old
      exact prepared.byteReads i (List.mem_flatMap.mpr ⟨t,List.mem_of_mem_drop member,read⟩)

end SP1Clean.Export.NativeShard.SpatialReads
