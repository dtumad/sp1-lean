import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialObserverByteReaders
import SP1Clean.Export.WriteJointObservation

/-! # Byte capacity of the spatial WRITE observation tables

Only the span, dispatcher, and hint allocation nodes request Byte lookups. The span
and dispatcher share the same padded call height. The allocation table uses the
height of all fresh nodes, including nodes consumed during this execution.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard WitnessGeneration
open WriteObservationAssembly WriteEffects.Witness WriteAllocation
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw

/-- The release preset pays the padded heights at both call slots and the fresh-node slot. -/
theorem observer_budget_le {limits : ResourceLimits} (preset : limits.LE InstalledAssembly.fixedProviderPreset) :
    observerByteBudget limits ≤ 403570688 := by
  have ticks : limits.ticks ≤ 2^24 := preset.2.1
  have boundary : limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
  have writes : limits.writeBytes ≤ 2^24 := preset.2.2.2.1
  have calls : demandHeight (min limits.events (limits.ticks / 264)) ≤ 2^16 :=
    demandHeight_le_pow (by omega)
  have nodes : demandHeight (min limits.allocatedHints ((limits.boundaryBytes + limits.writeBytes - 125) / 8)) ≤ 2^27 :=
    demandHeight_le_pow (by omega)
  simp only [observerByteBudget,observerByteCost,alignedWordByteWidth,observerByteWidths,
    List.getElem_cons_succ,List.getElem_cons_zero,Nat.zero_mul,Nat.add_zero]
  omega

/-- Replacing the five packet tables by the spatial block preserves the exact scheduled
Byte count of the observation rows. Each padded span, dispatch and allocation contributes
all its physical sites independently of its row activity. -/
theorem observer_byte_count {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    {entries : List Entry} (b : Block) (front : List (Table F))
    (roles : b.previous.map Table.component = packetComponents)
    (earlier : front.map Table.component = (tables ctx.source ctx.target).take 5)
    (cap : EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host))
    (s : SixTables entries ctx.source.host ctx.target.host) (metadata : Table F) (data : ProverData F)
    (realized : cap.Realized data) (hints plans : List (Table F)) (queue : hints.length = 2)
    (last : plans.length = 2)
    (spans : b.spans.length = demandHeight (inputs entries).packets.length)
    (words : b.words.length = demandHeight (WriteObservations.wordProbes (inputs entries).packets))
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries
      (front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans)) :
    (b.previous.flatMap (·.interactionsWith byte) ++
      ((front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans).drop 5).flatMap (·.interactionsWith byte)).length =
        observerByteSites entries := by
  have first : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length earlier)
  rw [List.drop_left' first,← List.flatMap_append]
  apply compiled_observer_byte_count ctx.image (HostHintQueueBoundary.initial ctx.target.host.io.hints) cap s metadata data
    realized _ _ _ (a := b.point.length) (b := b.probe.length) (c := b.packet.length) _ queue last
  · have matched : b.previous.map Table.component = front.map Table.component := roles.trans earlier.symm
    rw [List.map_append,matched,← List.map_append]
    exact prepared.registered
  · simp only [Block.previous,List.map_cons,List.map_nil,spans,words]

variable {ctx : InstalledAssembly.Context}

/-- The full verifier executes twelve Byte lookups for the public clock and program-counter limbs. -/
theorem verifier_byte_count (w : EnsembleWitness (withCumulativeResources ctx)) :
    (w.verifierInteractionsWith byte).length = 12 := by
  change ((withCumulativeResources ctx).verifierOperations.interactionValuesWith byte w.data.publicEnvironment).length = _
  rw [spatial_verifier_byte_values]
  exact WritePublicByteDemand.supervisor_count ..

/-- The actual suffix and header reservation, with its unweighted physical ledger cost. -/
noncomputable def observerAndVerifierByteSites (w : EnsembleWitness (withCumulativeResources ctx)) : ℕ :=
  (w.verifierInteractionsWith byte).length + ((w.tables.drop 98).flatMap (·.interactionsWith byte)).length

/-- Scheduled occurrence count and numeric capacity on the witness built from a release execution.
The twenty-five slots include all three accounting tables and both quiet-opening roles. -/
theorem compiled_observer_byte_reservation {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    {entries : List Entry} {readers : Readers} (emitted : native? ctx.image ctx.source events readers = some entries)
    (b : Block) {original : WriteProbe.AccessInventory.Source → Table F} {reg} (cert : b.Certified ctx original reg)
    (front : List (Table F)) (earlier : front.map Table.component = (tables ctx.source ctx.target).take 5)
    (cap : EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host))
    (s : SixTables entries ctx.source.host ctx.target.host) (metadata : Table F)
    (realized : cap.Realized data) (hints plans : List (Table F)) (queue : hints.length = 2)
    (last : plans.length = 2) (spans : b.spans.length = demandHeight packets.length)
    (words : b.words.length = demandHeight (WriteObservations.wordProbes packets))
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries
      (front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans)) :
    let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx (execution.1.1.mono bounds) routed data hint packets initial
    let spatial := install ctx ordered b.previous b.added cert.previous_roles cert.added_roles
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    observerAndVerifierByteSites full = 12 + observerByteSites entries ∧ observerAndVerifierByteSites full ≤ 403570700 := by
  intro bounds initial ordered spatial event full
  have tail := compiled_observer_byte_ledger (ctx := ctx) execution bounds routed data hint packets prepared b cert
  have authentic : packets = (inputs entries).packets := by
    obtain ⟨actual,built,_,observed,_⟩ := native_inputs (execution.1.1.mono bounds) readers
    cases Option.some.inj (emitted.symm.trans built)
    exact Option.some.inj (collected.symm.trans observed)
  have count : observerAndVerifierByteSites full = 12 + observerByteSites entries := by
    change (full.verifierInteractionsWith byte).length + ((full.tables.drop 98).flatMap (·.interactionsWith byte)).length = _
    rw [verifier_byte_count,show (full.tables.drop 98).flatMap (·.interactionsWith byte) = _ from tail]
    exact congrArg (12 + ·) (observer_byte_count b front cert.previous_roles earlier cap s metadata data realized hints plans queue last
      (authentic ▸ spans) (authentic ▸ words) prepared)
  have bounded := prepared.byteBound.trans (observer_budget_le preset)
  exact ⟨count,by omega⟩

/-- Provider regeneration leaves the full verifier and observation-suffix occurrence count intact. -/
theorem observerAndVerifierByteSites_replace (w : EnsembleWitness (withCumulativeResources ctx))
    (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w)) :
    observerAndVerifierByteSites (ByteFunding.replace ctx w typed) = observerAndVerifierByteSites w := by
  let full := ByteFunding.replace ctx w typed
  have sameSize := full.same_length.symm.trans w.same_length
  have same : ((full.tables.drop 98).map (·.interactionsWith byte)) = ((w.tables.drop 98).map (·.interactionsWith byte)) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_drop,sameSize]
    · intro i new old
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem new,← List.getElem?_eq_getElem old,
        List.getElem?_map,List.getElem?_map,List.getElem?_drop,List.getElem?_drop]
      exact ByteFunding.slot_ledger ctx w typed _ (Or.inr (by omega)) byte
  change (full.verifierInteractionsWith byte).length + _ = _
  rw [verifier_byte_count,observerAndVerifierByteSites,verifier_byte_count]
  exact congrArg (fun xs : List (List (Interaction F)) => 12 + xs.flatten.length) same

end SP1Clean.Export.NativeShard.SpatialReads
