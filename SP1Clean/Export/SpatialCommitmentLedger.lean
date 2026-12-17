module

import SP1Clean.Export.SpatialRetainedLedgers
public import SP1Clean.Export.SpatialByteReaders

/-! # Commitment declarations on the funded spatial witness

The sixteen original public and deferred COMMIT lanes consume the fixed statement's
declarations from slot 117. All padded requests and sixteen provider rows survive the
spatial construction, both resource installations and the final Byte provider replacement.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard Channels
open WriteProbe WriteObservationAssembly

private theorem off_names {cs : List (Component SP1Field)} (off : (CommitmentDeclaration.channel (p := SP1Prime)).toRaw.name ∉ cs.flatMap (fun c => c.circuit.channels.map RawChannel.name)) :
    ∀ c ∈ cs, CommitmentDeclaration.channel.toRaw ∉ c.circuit.channels :=
  fun c listed seen => off (List.mem_flatMap.mpr ⟨c,listed,List.mem_map_of_mem seen⟩)

private theorem declaration_scope (ctx : InstalledAssembly.Context) : RetainedLedger ctx CommitmentDeclaration.channel.toRaw where
  original id used := by
    have included := SnapshotMemoryEnsemble.view_channels_subset (p := SP1Prime) ctx.source.sail.memorySnapshot id used
    simp [CommitmentDeclaration.channel,byteChannel,memoryChannel,OrderedBoundary.channel,SnapshotMemoryEnsemble.channelName,
      StaticTable.channel,InitialMemoryLookup.membership,MemorySnapshot.registerTable,StaticTable.ofRows,Channel.toRaw] at included
  finals := off_names (of_decide_eq_true rfl)
  gap := ne_of_apply_ne RawChannel.name (by decide)
  clients role ram := by
    intro used
    have arity := List.mem_map_of_mem (f := RawChannel.arity) used
    revert arity
    cases role <;> cases ram <;> exact of_decide_eq_true rfl
  packet := off_names (of_decide_eq_true rfl)
  added c listed := by
    rcases List.mem_cons.mp listed with rfl | rest
    · intro used
      change CommitmentDeclaration.channel.toRaw ∈ [_,_,_] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with source | gap | version
      · exact (ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)) source
      · exact (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) gap
      · exact (ne_of_apply_ne RawChannel.name (of_decide_eq_true rfl)) version
    · obtain rfl := List.mem_singleton.mp rest
      intro used
      exact (ne_of_apply_ne RawChannel.arity (of_decide_eq_true rfl)) (List.mem_singleton.mp used)

private theorem native_registered (ctx : InstalledAssembly.Context) : CommitmentDeclaration.channel.toRaw ∈ (NativeShard.assembly ctx).channels :=
  List.mem_append_left _ (List.mem_append_left _ (declarations_registered ctx))

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile CumulativeInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- On the actual 123-table construction and after all 23 Byte suppliers are regenerated,
the canonical header and exact, field-fitting, balanced declaration ledger are retained. -/
theorem compiled_declarations {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) {original : AccessInventory.Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg) :
    let run := execution.1.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := accountReads event
    let typed := compiled_byte_readers (ctx := ctx) execution bounds routed data hint packets prepared b cert
    let funded := ByteFunding.replace ctx full typed
    CheckedLedger (full.interactionsWith CommitmentDeclaration.channel.toRaw) (CommitmentReaders.sites execution.1.1) ∧
      funded.publicInput = ctx.header ∧ CheckedLedger (funded.interactionsWith CommitmentDeclaration.channel.toRaw) (CommitmentReaders.sites execution.1.1) := by
  intro run initial ordered spatial event full typed funded
  have before := (declaration_scope ctx).compiled (native_registered ctx) run routed data hint packets initial
    b.previous b.added cert.previous_roles cert.added_roles
  have prior := fundedWitness_declarations (ctx := ctx) execution bounds routed data hint packets prepared
  have checked : CheckedLedger (full.interactionsWith CommitmentDeclaration.channel.toRaw) (CommitmentReaders.sites execution.1.1) :=
    Eq.mpr (congrArg (fun xs => CheckedLedger xs (CommitmentReaders.sites execution.1.1)) before) prior
  have kept := ByteFunding.other_ledger ctx full typed CommitmentDeclaration.channel.toRaw (ne_of_apply_ne RawChannel.name (by decide))
  refine ⟨checked,?_,Eq.mpr (congrArg (fun xs => CheckedLedger xs (CommitmentReaders.sites execution.1.1)) kept) checked⟩
  calc funded.publicInput = full.publicInput := ByteFunding.header ctx full typed
       _ = event.publicInput := CumulativeInstallation.compile_header _ (dispatchSlot ctx) event _
       _ = spatial.publicInput := ProgramCounterInstallation.compile_publicInput _ _ _ spatial _
       _ = ordered.publicInput := install_header ctx ordered b.previous b.added cert.previous_roles cert.added_roles
       _ = initial.publicInput := OrderedGaps.withSnapshots_publicInput ctx run routed data hint packets initial
       _ = ctx.header := (fundedWitness_rows (ctx := ctx) execution bounds routed data hint packets prepared).1

end SP1Clean.Export.NativeShard.SpatialReads
