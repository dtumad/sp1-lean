import SP1Clean.Export.BootGeometry

/-! # Public registry of the installed boot tables

Changing either endpoint can change a channel's guarantees and the data in a
fixed table. Project the two registries before comparing them. Each verifier
channel reads the preceding channel names. The program counter and cumulative
resource checks also read the preceding table names.
-/

namespace SP1Clean.Export.BootExecution.Registry

open Air.Flat Semantics Machine Soundness FormalModel
open NativeShard.SpatialReads.Payload

private abbrev Fp := ZMod SP1Prime
private abbrev Shard := Ensemble Fp SP1PublicIO
private def entry (ch : RawChannel Fp) := (ch.name, ch.arity)

private theorem names_of {xs ys : List (RawChannel Fp)} (same : xs.map entry = ys.map entry) :
    xs.map RawChannel.name = ys.map RawChannel.name := by
  simpa only [List.map_map, Function.comp_def, entry] using congrArg (List.map Prod.fst) same

private theorem verifier {a b : Shard} {s t : String} (stem : s = t)
    (same : a.channels.map entry = b.channels.map entry) :
    (a.channels ++ [VerifierChannel.channel s a]).map entry =
      (b.channels ++ [VerifierChannel.channel t b]).map entry := by
  rw [List.map_append, List.map_append, same]
  simp only [VerifierChannel.channel, VerifierChannel.channelName, VerifierChannel.channelNames,
    names_of same, stem]

private theorem public_step {a b : Shard} {x y : PublicVerifier Fp SP1PublicIO}
    (stem : x.name = y.name) (same : a.channels.map entry = b.channels.map entry) :
    (x.install a).channels.map entry = (y.install b).channels.map entry :=
  verifier stem same

private theorem closed_step {a b : Shard} {x y : ClosedVerifier Fp}
    {ha : x.circuit.channels ⊆ a.channels} {hb : y.circuit.channels ⊆ b.channels}
    (stem : x.name = y.name) (same : a.channels.map entry = b.channels.map entry) :
    (x.install a ha).channels.map entry = (y.install b hb).channels.map entry :=
  verifier stem same

private theorem same_names {keep : RawChannel Fp → Prop} {a b : Shard}
    (same : Ensemble.SameRows keep a b) :
    b.tables.map (·.circuit.name) = a.tables.map (·.circuit.name) := by
  apply List.ext_getElem
  · simp only [List.length_map, same.length]
  · intro i _ right
    rw [List.getElem_map, List.getElem_map]
    exact (same.slot ⟨i, by simpa only [List.length_map] using right⟩).name.symm

private abbrev finish (ctx : InstalledAssembly.Context) :=
  SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

variable (ctx other : InstalledAssembly.Context)

private theorem word_name :
    (WriteProbe.QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name =
      (WriteProbe.QuietOpening.source (p := SP1Prime) other.source.sail.memory).name := by
  simp only [WriteProbe.QuietOpening.source, ByteMemory.wordTable, StaticTable.ofRows]

private theorem key {R : TypeMap} [ProvableType R] (t : StaticTable Fp R) :
    entry t.channel.toRaw = (t.name, size (StaticTable.Entry R)) := rfl

private theorem source_name (s t : MemorySnapshot) :
    (s.registerTable (p := SP1Prime)).name = (t.registerTable (p := SP1Prime)).name := by
  simp only [MemorySnapshot.registerTable, StaticTable.ofRows]

private theorem provider_key {R : TypeMap} [ProvableType R] (t : StaticTable Fp R) (h) :
    (t.component h).circuit.name = t.name ++ ".provider" := rfl

variable (image : ctx.image = other.image)
include image

-- Peel off the four fresh verifier channels without reducing their string computations.
private theorem supervisor_channels :
    (WriteSourceRegistry.base ctx.image ctx.source ctx.target (finish ctx)).channels.map entry =
      (WriteSourceRegistry.base other.image other.source other.target (finish other)).channels.map entry := by
  simp only [WriteSourceRegistry.base, HostObserved.ensemble, ClosedVerifier.withInteractions,
    HostObserved.producers, HostOrdinaryReceipts.ensemble, HostSailBoundary.ensemble]
  refine public_step ?_ ?_
  · rfl
  unfold HostFinalMemory.ensemble
  refine closed_step ?_ ?_
  · simp only [FinalMemoryChangeBoundary.closed]
  simp only [HostFinalMemory.withReceipts, HostFinalMemory.withRegisters, FinalReceiptEnsemble.install,
    Ensemble.replaceComponent, HostFinalMemory.base, Soundness.HostHintQueueBoundary.ensemble, HaltPadding.install]
  refine closed_step ?_ ?_
  · rfl
  simp only [HostHintReadLocal.ensemble, HostLocalHandoff.ensemble, HostLocalCore.ensemble]
  refine public_step ?_ ?_
  · rfl
  simp only [HostLocalCore.baseEnsemble, HostLocalCore.registry, LocalCore.baseEnsemble,
    HostFinalMemory.sourceChannels, List.map_append, List.map_cons, List.map_nil, key,
    source_name ctx.source.sail.memorySnapshot other.source.sail.memorySnapshot,
    InitialMemoryLookup.membership, FinalRegisterValue.membership, image]

private theorem supervisor_tables :
    (WriteSourceRegistry.base ctx.image ctx.source ctx.target (finish ctx)).tables.map (·.circuit.name) =
      (WriteSourceRegistry.base other.image other.source other.target (finish other)).tables.map (·.circuit.name) := by
  simp only [WriteSourceRegistry.base, HostObserved.table_names, HostFinalMemory.Installed,
    HostFinalMemory.tables_eq, HostFinalMemory.beforeChecks, List.map_set, HostLocalCore.tables_names,
    ProtectedLocalCore.tables_names, LocalCore.tables, LocalCore.afterSourceTables, List.map_append,
    SnapshotMemoryEnsemble.views_eq, SnapshotMemoryEnsemble.registerMembership, SnapshotMemoryEnsemble.ramMembership,
    HostHintReadLocal.sourceResources, HostHintReadLocal.bankResources, FinalMemoryChecks.checkTables,
    List.map_cons, List.map_nil, provider_key,
    source_name ctx.source.sail.memorySnapshot other.source.sail.memorySnapshot,
    InitialMemoryLookup.membership, FinalRegisterValue.membership, image]
  simp only [SnapshotMemoryEnsemble.registerView, SnapshotMemoryEnsemble.ramView,
    OrderedMemoryEnsemble.providerView, OrderedMemoryProvider.circuit, Circuit.Guarded.circuit,
    OrderedMemoryProvider.activeCircuit, SnapshotRegisterProvider.circuit, SnapshotRamProvider.circuit,
    HostHintQueue.source, HostHintQueue.sourceWord, StaticTable.payloadComponent, StaticTable.payloadProvider,
    FinalRegisterCheck.circuit, FinalRamCheck.circuit, FinalRegisterCheck.activeCircuit,
    FinalRamCheck.activeCircuit]

private theorem native_channels :
    (NativeShard.assembly ctx).channels.map entry = (NativeShard.assembly other).channels.map entry := by
  unfold NativeShard.assembly ResourceEnsemble.install
  refine public_step ?_ ?_
  · rfl
  unfold CommitmentEnsemble.install
  refine public_step ?_ ?_
  · rfl
  simp only [CommitmentEnsemble.withSource, NativeShard.observer, WriteObservationAssembly.native,
    WriteObservationAssembly.assembly]
  refine public_step ?_ ?_
  · rfl
  change (WriteObservationAssembly.channels ++
    (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target (finish ctx)).channels).map entry =
    (WriteObservationAssembly.channels ++
    (WriteSourceRegistry.withSources other.image other.source other.target (finish other)).channels).map entry
  simp only [WriteSourceRegistry.channels_eq, List.map_append, List.map_cons, supervisor_channels ctx other image]

/-- The original shard's channel names fix its public verifier names. -/
theorem native_channel_names :
    (NativeShard.assembly ctx).channels.map RawChannel.name =
      (NativeShard.assembly other).channels.map RawChannel.name :=
  names_of (native_channels ctx other image)

private theorem native_tables :
    (NativeShard.assembly ctx).tables.map (·.circuit.name) =
      (NativeShard.assembly other).tables.map (·.circuit.name) := by
  simp only [NativeShard.SpatialReads.original_components, List.map_append, WriteSourceRegistry.names_eq]
  refine congrArg₂ List.append (congrArg₂ List.append (supervisor_tables ctx other image) ?_) ?_
  · simp only [WriteObservationAssembly.tables, List.map_cons, List.map_nil, WriteEffects.streamComponent,
      WriteEffects.blockComponent, StaticTable.payloadComponent, StaticTable.payloadProvider,
      HostHintSnapshot.component, HostHintSnapshot.circuit, HostHintSnapshot.Seal.component, HostHintSnapshot.Seal.circuit,
      WriteEffects.closeComponent, WriteEffects.closeCircuit]
  · rfl

attribute [local irreducible] NativeShard.assembly

private theorem spatial_channels :
    (NativeShard.SpatialReads.assembly ctx).channels.map entry =
      (NativeShard.SpatialReads.assembly other).channels.map entry := by
  have word : entry (WriteProbe.QuietOpening.source ctx.source.sail.memory).channel.toRaw =
      entry (WriteProbe.QuietOpening.source other.source.sail.memory).channel.toRaw :=
    by rw [key, key, word_name ctx other]
  exact congrArg₂ List.cons word (congrArg (List.cons (entry OrderedMemoryGap.channel.toRaw))
    (native_channels ctx other image))

private theorem spatial_tables :
    (NativeShard.SpatialReads.assembly ctx).tables.map (·.circuit.name) =
      (NativeShard.SpatialReads.assembly other).tables.map (·.circuit.name) := by
  simp only [(NativeShard.SpatialReads.appended ctx).tables, (NativeShard.SpatialReads.appended other).tables,
    NativeShard.OrderedGaps.boundary_layout, List.map_append, List.map_drop, native_tables ctx other image]
  refine congrArg₂ List.append (congrArg₂ List.append ?_ rfl) ?_
  · have same := congrArg (List.take 3) (native_tables ctx other image)
    rw [← List.map_take, ← List.map_take, NativeShard.OrderedGaps.original_prefix,
      NativeShard.OrderedGaps.original_prefix] at same
    exact same
  · exact congrArg (fun n => ["sp1.native.write_quiet_opening", n ++ ".provider"]) (word_name ctx other)

attribute [local irreducible] NativeShard.SpatialReads.assembly

/-- The event counter chooses the same fresh name in both installations. -/
theorem pc_name :
    ProgramCounterInstallation.name (NativeShard.SpatialReads.assembly ctx) =
      ProgramCounterInstallation.name (NativeShard.SpatialReads.assembly other) := by
  exact congrArg (VerifierChannel.freshName "sp1.native.program.event_count")
    (congrArg₂ List.append (names_of (spatial_channels ctx other image)) (spatial_tables ctx other image))

private theorem counted_channels :
    (NativeShard.SpatialReads.withEventCounter ctx).channels.map entry =
      (NativeShard.SpatialReads.withEventCounter other).channels.map entry :=
  congrArg₂ List.cons (congrArg (fun n => entry (WeightedCounter.channel Fp n)) (pc_name ctx other image))
    (spatial_channels ctx other image)

private theorem counted_tables :
    (NativeShard.SpatialReads.withEventCounter ctx).tables.map (·.circuit.name) =
      (NativeShard.SpatialReads.withEventCounter other).tables.map (·.circuit.name) := by
  unfold NativeShard.SpatialReads.withEventCounter
  rw [(ProgramCounterInstallation.appended _ _ _ _).tables, (ProgramCounterInstallation.appended _ _ _ _).tables,
    List.map_append, List.map_append, same_names (ProgramCounterInstallation.decoration _ _ _),
    same_names (ProgramCounterInstallation.decoration _ _ _)]
  exact congrArg₂ List.append (spatial_tables ctx other image) (congrArg (fun n => [n]) (pc_name ctx other image))

attribute [local irreducible] NativeShard.SpatialReads.withEventCounter

/-- Both generated resource names depend only on the preceding public registry. -/
theorem host_names :
    NativeShard.SpatialReads.HostResources.names ctx = NativeShard.SpatialReads.HostResources.names other := by
  exact congrArg CumulativeBudget.Names.fresh
    (congrArg₂ List.append (names_of (counted_channels ctx other image)) (counted_tables ctx other image))

private theorem host_tables :
    (NativeShard.SpatialReads.HostResources.assembly ctx).tables.map (·.circuit.name) =
      (NativeShard.SpatialReads.HostResources.assembly other).tables.map (·.circuit.name) := by
  rw [(NativeShard.SpatialReads.HostResources.appended ctx).tables,
    (NativeShard.SpatialReads.HostResources.appended other).tables, List.map_append, List.map_append,
    same_names (NativeShard.SpatialReads.HostResources.retained ctx),
    same_names (NativeShard.SpatialReads.HostResources.retained other)]
  unfold NativeShard.SpatialReads.HostResources.readPrefix
  rw [same_names (CumulativeInstallation.retained _ _), same_names (CumulativeInstallation.retained _ _)]
  exact congrArg₂ List.append (counted_tables ctx other image)
    (congrArg (fun n : CumulativeBudget.Names => [n.charges, n.totals]) (host_names ctx other image))

private theorem host_channels :
    (NativeShard.SpatialReads.HostResources.assembly ctx).channels.map entry =
      (NativeShard.SpatialReads.HostResources.assembly other).channels.map entry :=
  congrArg₂ (fun n xs => entry (CumulativeBudget.stateChannel n).toRaw ::
    entry (CumulativeBudget.chargeChannel n).toRaw :: xs)
    (host_names ctx other image) (counted_channels ctx other image)

attribute [local irreducible] NativeShard.SpatialReads.HostResources.assembly

private theorem seal_tables :
    (NativeShard.SpatialReads.HintPeaks.prior ctx).tables.map (·.circuit.name) =
      (NativeShard.SpatialReads.HintPeaks.prior other).tables.map (·.circuit.name) := by
  change ((NativeShard.SpatialReads.HostResources.assembly ctx).tables.set 109
      (NativeShard.SpatialReads.HostResources.allocationSeal ctx)).map _ =
    ((NativeShard.SpatialReads.HostResources.assembly other).tables.set 109
      (NativeShard.SpatialReads.HostResources.allocationSeal other)).map _
  have installed (x : InstalledAssembly.Context) :
      (NativeShard.SpatialReads.HostResources.allocationSeal x).circuit.name = HostHintSnapshot.Seal.name := rfl
  rw [List.map_set, List.map_set, installed, installed, host_tables ctx other image]

/-- Every physical table retains its original public data key in registry order. -/
theorem table_names :
    (assembly ctx).tables.map (·.circuit.name) = (assembly other).tables.map (·.circuit.name) := by
  rw [(appended ctx).tables, (appended other).tables, List.map_append, List.map_append,
    same_names (preserved ctx), same_names (preserved other)]
  unfold prior
  rw [(NativeShard.SpatialReads.HintPeaks.appended ctx).tables,
    (NativeShard.SpatialReads.HintPeaks.appended other).tables, List.map_append, List.map_append,
    NativeShard.SpatialReads.HintPeaks.marked_names, NativeShard.SpatialReads.HintPeaks.marked_names]
  have hints (x : InstalledAssembly.Context) :
      (NativeShard.SpatialReads.HintPeaks.extra x).map (·.circuit.name) =
        ["sp1.native.hint_suffix_occupancy.source", "sp1.native.hint_suffix_step"] := rfl
  have payload (x : InstalledAssembly.Context) :
      (extra x).map (·.circuit.name) =
        ([.payloadRam, .payloadHost, .payloadContribution, .payloadSummary, .payloadCut] :
          List NativeShard.SpatialReads.HintPeaks.NewName).map NativeShard.SpatialReads.HintPeaks.NewName.text := rfl
  rw [seal_tables ctx other image, hints, hints, payload, payload]

/-- The ordered channel registry fixes each name together with its message arity. -/
theorem channels :
    ((assembly ctx).channels.map fun ch => (ch.name, ch.arity)) =
      ((assembly other).channels.map fun ch => (ch.name, ch.arity)) := by
  have host := host_channels ctx other image
  change (NativeShard.SpatialReads.Payload.channels ++ HintNodeOccupancy.nodeTicket.toRaw ::
      HintNodeOccupancy.channel.toRaw :: (NativeShard.SpatialReads.HostResources.assembly ctx).channels).map entry =
    (NativeShard.SpatialReads.Payload.channels ++ HintNodeOccupancy.nodeTicket.toRaw ::
      HintNodeOccupancy.channel.toRaw :: (NativeShard.SpatialReads.HostResources.assembly other).channels).map entry
  simp only [List.map_append, List.map_cons, host]

end SP1Clean.Export.BootExecution.Registry
