module

public import SP1Clean.Export.SpatialRetainedObserverRows
public import SP1Clean.Export.SpatialReadBlock
public import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.WriteObservationHandoff
import SP1Clean.Export.SpatialReadLedgerRegistry

/-! # WRITE effects on the generated spatial observer

The release collector supplies the same packet batch to the new span and aligned-word
tables and to the retained classifier and decoder. Each physical pair spends twice
the padded demand on its effect channel.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteObservationAssembly
open WriteEffects.Witness WriteProbe

/-- The two handoffs from replaced packet tables to retained host-effect tables. -/
inductive BufferEffect where
  | header | word

/-- Complete header or aligned-word receipt, at its released physical payload type. -/
@[expose] def BufferEffect.channel : BufferEffect → RawChannel SP1Field
  | .header => WriteBuffer.effectHeaderChannel.toRaw
  | .word => WriteBuffer.wordChannel.toRaw

/-- Number of physical occurrences on the two tables, including each disabled slot. -/
@[expose] def BufferEffect.sites (packets : List WriteObservations.Packet) : BufferEffect → Nat
  | .header => 2 * WitnessGeneration.demandHeight packets.length
  | .word => 2 * WitnessGeneration.demandHeight (WriteObservations.wordProbes packets)

/-- Both spatial buffer arrays are generated from the same chronological release observations. -/
@[expose] def Block.FromBuffer (b : Block) (events : List ExecutionEvent) (packets : List WriteObservations.Packet) (data : ProverData SP1Field) : Prop :=
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  ∃ hs hw, b.spans = WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hs ∧
    b.words = WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw

variable {ctx : InstalledAssembly.Context}

private theorem extra_empty (b : Block) (roles : b.added.map Table.component = extra ctx) (k : BufferEffect) :
    b.added.flatMap (·.interactionsWith k.channel) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro t used
  apply t.interactionsWith_nil_of_channel_not_mem
  intro present
  have rs : t.component ∈ extra ctx := roles ▸ List.mem_map_of_mem used
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at rs
  have names := List.mem_map_of_mem (f := RawChannel.name) present
  rcases rs with first | last <;> rw [‹t.component = _›] at names
  all_goals
    change k.channel.name ∈ (QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _ at names
    rw [QuietOpening.source,ByteMemory.wordTable] at names
    cases k <;> revert names <;> exact of_decide_eq_true rfl

variable {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile CumulativeInstallation.compile install OrderedGaps.withSnapshots fundedWitness

private theorem compiled_effect_window {entries : List Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) {original : WriteProbe.AccessInventory.Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg)
    (k : BufferEffect) :
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith k.channel =
      (b.previous ++ suffix.drop (packetWindow ctx).count).flatMap (·.interactionsWith k.channel) := by
  intro initial ordered spatial event full
  have fresh : k.channel ∈ channels := by cases k <;> simp [BufferEffect.channel,channels]
  have registry := observer_protocol_registered ctx k.channel fresh
  have head := private_observer_prefix ctx ordered k.channel fresh (by apply ne_of_apply_ne RawChannel.name; cases k <;> decide)
    (by apply ne_of_apply_ne RawChannel.name; cases k <;> decide) (by apply ne_of_apply_ne RawChannel.name; cases k <;> decide)
  have tail := retained_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared k.channel
    (by apply ne_of_apply_ne RawChannel.name; cases k <;> decide)
  have first := CumulativeInstallation.compile_prior (withEventCounter ctx) (dispatchSlot ctx) event ctx.limits.readBytes k.channel (List.mem_cons_of_mem _ registry)
  have next := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events k.channel registry
  rw [show full.interactionsWith k.channel = spatial.interactionsWith k.channel from first.trans next,
    install_ledger, head.1, head.2,
    show (ordered.tables.drop ((packetWindow ctx).start + (packetWindow ctx).count)).flatMap
      (·.interactionsWith k.channel) = _ from tail,
    extra_empty b cert.added_roles k,List.nil_append,List.nil_append,List.append_nil,List.flatMap_append]

/-- The complete spatial and Byte-funded witnesses pay for both effect buses. The
packet and effect collectors agree on the original chronological entries, so the
new sender and retained receiver use identical payloads at their padded heights. -/
theorem compiled_buffer_effects
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    {entries : List Entry} {readers : WriteAllocation.Readers} (emitted : native? ctx.image ctx.source events readers = some entries)
    (b : Block) {original : WriteProbe.AccessInventory.Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg)
    (buffer : b.FromBuffer events packets data)
    (front : List (Table SP1Field)) (earlier : front.map Table.component = (tables ctx.source ctx.target).take 5)
    (cap : EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host))
    (s : SixTables entries ctx.source.host ctx.target.host) (metadata : Table SP1Field) (realized : cap.Realized data)
    (hints plans : List (Table SP1Field))
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries
      (front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans)) :
    let limits := InstalledAssembly.nativeBounds preset
    let initial := fundedWitness (ctx := ctx) execution limits routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono limits) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    ∀ k : BufferEffect, CheckedLedger (full.interactionsWith k.channel) (k.sites packets) ∧
      ∀ typed, CheckedLedger ((ByteFunding.replace ctx full typed).interactionsWith k.channel) (k.sites packets) := by
  intro limits initial ordered spatial event full k
  have authentic : packets = (inputs entries).packets := by
    obtain ⟨actual,built,_,observed,_⟩ := native_inputs (execution.1.1.mono limits) readers
    cases Option.some.inj (emitted.symm.trans built)
    exact Option.some.inj (collected.symm.trans observed)
  let tail := fundedSuffix s data (effectMiddle cap data metadata) hints plans
  let xs := b.previous ++ tail
  have first : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length earlier)
  have same : b.previous.map Table.component = front.map Table.component := cert.previous_roles.trans earlier.symm
  have roles : xs.map Table.component = tables ctx.source ctx.target := by
    change (b.previous ++ tail).map _ = _
    rw [List.map_append,same,← List.map_append]
    exact prepared.registered
  have window := compiled_effect_window (ctx := ctx) execution limits routed data hint packets prepared b cert k
  change full.interactionsWith k.channel = (b.previous ++ (front ++ tail).drop 5).flatMap _ at window
  rw [List.drop_left' first] at window
  have physical := window.trans (selected_suffix_ledger xs roles k.channel)
  suffices checked : CheckedLedger (full.interactionsWith k.channel) (k.sites packets) by
    refine ⟨checked,fun typed => ?_⟩
    rw [ByteFunding.other_ledger ctx full typed k.channel (by apply ne_of_apply_ne RawChannel.name; cases k <;> decide)]
    exact checked
  rw [physical]
  obtain ⟨_,_,_,headers,words,_⟩ := realized
  rw [authentic] at buffer ⊢
  obtain ⟨hs,hw,spanRows,wordRows⟩ := buffer
  let requests := WriteEffects.requestTable ((inputs entries).dispatches.map WriteEffects.Dispatch.request) data cap.requests
  let decoders := WriteEffects.octetTable (entries.flatMap Entry.decoderRows) data cap.decoders
  cases k with
  | header =>
    have support : selectedSlots ctx.source ctx.target (BufferEffect.channel .header) = [3,5] := rfl
    have sender : xs[3]? = some b.spans := rfl
    have receiver : xs[5]? = some requests := rfl
    simp only [support,List.flatMap_cons,List.flatMap_nil,show (3 : Fin 19).val = 3 from rfl,
      show (5 : Fin 19).val = 5 from rfl,sender,receiver,Option.toList_some,List.append_nil]
    rw [spanRows]
    exact ⟨headers.count,headers.signed,headers.fits,headers.matched⟩
  | word =>
    have support : selectedSlots ctx.source ctx.target (BufferEffect.channel .word) = [4,6] := rfl
    have sender : xs[4]? = some b.words := rfl
    have receiver : xs[6]? = some decoders := rfl
    simp only [support,List.flatMap_cons,List.flatMap_nil,show (4 : Fin 19).val = 4 from rfl,
      show (6 : Fin 19).val = 6 from rfl,sender,receiver,Option.toList_some,List.append_nil]
    rw [wordRows]
    exact ⟨words.count,words.signed,words.fits,words.matched⟩

end SP1Clean.Export.NativeShard.SpatialReads
