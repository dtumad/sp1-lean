import SP1Clean.Export.OrderedMemoryGapInstallation
import SP1Clean.Proofs.Completeness.WriteQuietOpeningTable
import SP1Clean.Proofs.Completeness.WordIntervalReads

/-! # Spatial WRITE opening and fixed aligned-word membership in the original shard

The ordered Memory providers already own the rank-pair channel. One new fixed source
and one opening component attach to that registry. The five temporal and packet roles
occupy their original observer positions.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Air.Flat Circuit Semantics Soundness TraceGen WriteProbe WriteObservationAssembly
open OrderedMemoryGapProviders SnapshotMemoryEnsemble
private abbrev F := ZMod SP1Prime
private abbrev wordName := "sp1.native.write_source_words"
variable (ctx : InstalledAssembly.Context)
private abbrev mem := ctx.source.sail.memory
private abbrev source := QuietOpening.source (p := SP1Prime) (mem ctx)

/-- The opening table and its snapshot-owned fixed word source. -/
def extra : List (Component F) :=
  [QuietOpening.component (mem ctx), (source ctx).component (WordIntervalReads.index_bound (mem ctx) _)]

private theorem source_name : (source ctx).name = wordName := by
  simp only [source,QuietOpening.source,ByteMemory.wordTable,StaticTable.ofRows,wordName]

private theorem extra_names : (extra ctx).map (·.circuit.name) =
    ["sp1.native.write_quiet_opening","sp1.native.write_source_words.provider"] := by
  change ["sp1.native.write_quiet_opening",(source ctx).name ++ ".provider"] = _
  rw [source_name]
  rfl

private theorem verifier_name (stem : String) (ens : Ensemble F SP1PublicIO) :
    wordName ≠ (VerifierChannel.channel stem ens).name := by
  intro equal
  have ending := congrArg (fun n : String => n.toList.getLast?) equal
  change (some 's' : Option Char) = _ at ending
  change (some 's' : Option Char) = (VerifierChannel.channelName stem ens).toList.getLast? at ending
  simp [VerifierChannel.channelName,List.replicate_succ'] at ending

/-- The new protocol has no verifier, table or registered channel in the old shard. -/
private theorem wordChannelFresh : wordName ∉ (NativeShard.assembly ctx).channels.map RawChannel.name := by
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have original := WriteSourceRegistry.fresh_of_registry ctx.image ctx.source ctx.target final wordName
    (by decide) (by
      simp only [HostLocalCore.registry,LocalCore.baseEnsemble,sp1Ensemble_channels,
        HostFinalMemory.sourceChannels,HostFinalMemory.receiptChannels,HostFinalMemory.externalChannels,
        List.map_cons,List.map_nil,List.cons_append,List.nil_append,StaticTable.channel,StaticTable.ofRows,
        MemorySnapshot.registerTable,ProgramImage.writePermissionTable,InitialMemoryLookup.membership,
        FinalRegisterValue.membership,Channel.toRaw_name]
      exact of_decide_eq_true rfl)
  simp only [NativeShard.assembly,ResourceEnsemble.install,CommitmentEnsemble.install,
    CommitmentEnsemble.withSource,NativeShard.observer,WriteObservationAssembly.native,WriteObservationAssembly.assembly,
    WriteObservationAssembly.withCursors,WriteObservationAssembly.preprocessing,PublicVerifier.install,
    ClosedVerifier.withInteractions,WriteSourceRegistry.channels_eq,List.map_append,List.map_cons,List.map_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨⟨⟨⟨by decide,by decide,original⟩,verifier_name _ _⟩,verifier_name _ _⟩,verifier_name _ _⟩


/-- The aligned-word snapshot channel is genuinely fresh in the ordered shard. -/
theorem word_channel_absent : (source ctx).channel.toRaw ∉ (OrderedGaps.assembly ctx).channels := by
  intro listed
  have name := List.mem_map_of_mem (f := RawChannel.name) listed
  change (source ctx).name ∈ (OrderedMemoryGap.channel (p := SP1Prime)).name :: (NativeShard.assembly ctx).channels.map RawChannel.name at name
  rw [source_name,List.mem_cons] at name
  exact name.elim (by decide : wordName ≠ (OrderedMemoryGap.channel (p := SP1Prime)).name) (wordChannelFresh ctx)

private theorem names_unchanged :
    (OrderedGaps.assembly ctx).tables.map (·.circuit.name) = (NativeShard.assembly ctx).tables.map (·.circuit.name) := by
  change ((_ ++ (NativeShard.assembly ctx).tables.drop 3).map (·.circuit.name)) = _
  rw [List.map_append]
  change (OrderedGaps.originalComponents ctx.source.sail.memorySnapshot).map (·.circuit.name) ++ _ = _
  rw [← OrderedGaps.original_prefix,← List.map_append,List.take_append_drop]

private abbrev newNames := ["sp1.native.write_quiet_opening","sp1.native.write_source_words.provider"]

private theorem supervisor_fresh (image : ProgramImage) (initial target : ExecutionSnapshot) (last : HostHintQueue.State F) :
    List.Disjoint ((WriteSourceRegistry.base image initial target last).tables.map (·.circuit.name)) newNames := by
  rw [WriteSourceRegistry.base,HostObserved.table_names]
  simp only [HostFinalMemory.Installed,HostFinalMemory.ensemble,ClosedVerifier.install,HostFinalMemory.withReceipts,
        HostFinalMemory.withRegisters,FinalReceiptEnsemble.install,Ensemble.replaceComponent,HostFinalMemory.base,
        HostHintQueueBoundary.ensemble,HaltPadding.install,HostHintReadLocal.ensemble,HostLocalHandoff.ensemble,
        HostLocalCore.ensemble,PublicVerifier.install,HostLocalCore.baseEnsemble]
  simp only [List.map_set,HostLocalCore.tables_names,ProtectedLocalCore.tables_names,LocalCore.tables,
        LocalCore.afterSourceTables,List.map_append,List.map_cons,List.map_nil,SnapshotMemoryEnsemble.registerMembership,
        StaticTable.component,StaticTable.provider,MemorySnapshot.registerTable,StaticTable.ofRows,FinalMemoryChecks.checkTables,
        FinalRegisterValue.membership,HostHintReadLocal.sourceResources,HostHintReadLocal.bankResources,HostHintQueue.source,
        HostHintQueue.sourceWord,StaticTable.payloadComponent,StaticTable.payloadProvider]
  intro n used fresh
  rcases List.mem_cons.mp fresh with rfl | right
  · revert used
    exact of_decide_eq_true rfl
  · obtain rfl := List.mem_singleton.mp right
    revert used
    exact of_decide_eq_true rfl

private theorem observer_fresh (a b : ExecutionSnapshot) :
    List.Disjoint ((WriteObservationAssembly.tables a b).map (·.circuit.name)) newNames := by
  intro n present fresh
  rcases List.mem_cons.mp fresh with rfl | right
  · revert present
    exact of_decide_eq_true rfl
  · obtain rfl := List.mem_singleton.mp right
    revert present
    exact of_decide_eq_true rfl

private theorem freshTables : List.Disjoint ((OrderedGaps.assembly ctx).tables.map (·.circuit.name))
    ((extra ctx).map (·.circuit.name)) := by
  rw [names_unchanged,NativeShard.tables_eq,List.map_append,extra_names]
  let last := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have observerNames : (NativeShard.observer ctx).tables.map (·.circuit.name) =
      (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target last).tables.map (·.circuit.name) ++
        (WriteObservationAssembly.tables ctx.source ctx.target).map (·.circuit.name) := List.map_append ..
  rw [observerNames,WriteSourceRegistry.names_eq,List.disjoint_append_left,List.disjoint_append_left]
  refine ⟨⟨supervisor_fresh ..,observer_fresh ..⟩,?_⟩
  intro n present used
  obtain rfl := List.mem_singleton.mp present
  exact (by decide : "sp1.native.commitment_declaration.source" ∉ newNames) used

private theorem extra_channels :
    ∀ c ∈ extra ctx, c.circuit.channels ⊆ (source ctx).channel.toRaw :: (OrderedGaps.assembly ctx).channels := by
  let s := ctx.source.sail.memorySnapshot
  let last := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have embed (ch : RawChannel F) (registered : ch ∈ (preprocessing ctx.image ctx.source ctx.target last).channels) :
      ch ∈ (NativeShard.assembly ctx).channels :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ registered))
  have ver : (versionChannel (p := SP1Prime)).toRaw ∈ (NativeShard.assembly ctx).channels :=
    embed _ (List.mem_append_left _ (show versionChannel.toRaw ∈ WriteObservationAssembly.channels from List.mem_cons_self))
  let pos : TableSlot (preprocessing ctx.image ctx.source ctx.target last).tables WriteBuffer.spanComponent :=
    WriteObservationAssembly.slot ctx.image ctx.source ctx.target last 3
  have byte := embed Channels.byteChannel.toRaw ((preprocessing ctx.image ctx.source ctx.target last).tables_channels _
    (pos.component_eq ▸ List.getElem_mem pos.index.isLt)
    (show Channels.byteChannel.toRaw ∈ WriteBuffer.spanComponent.circuit.channels from List.mem_cons_self))
  intro c listed ch used
  change ch ∈ _ :: OrderedMemoryGap.channel.toRaw :: (NativeShard.assembly ctx).channels
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · change ch ∈ ([(source ctx).channel.toRaw,OrderedMemoryGap.channel.toRaw] ++ List.replicate 8 Channels.byteChannel.toRaw ++ [versionChannel.toRaw]) at used
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at used
    rcases used with ((rfl | rfl) | ⟨_,rfl⟩) | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ byte)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ver)
  · change ch ∈ [(source ctx).channel.toRaw] at used
    exact List.mem_singleton.mp used ▸ List.mem_cons_self

/-- The full 120-table spatial endpoint registry. The existing ROM can independently
receive the one-table public event counter after the spatial rows have been installed. -/
def assembly : Ensemble F SP1PublicIO :=
  let old := OrderedGaps.assembly ctx
  { old with
    tables := old.tables ++ extra ctx
    channels := (source ctx).channel.toRaw :: old.channels
    unique_names := by
      rw [List.map_append,List.nodup_append']
      exact ⟨old.unique_names,by rw [extra_names]; decide,freshTables ctx⟩
    unique_channel_names := List.nodup_cons.mpr ⟨by
      change (source ctx).name ∉ (OrderedMemoryGap.channel (p := SP1Prime)).name :: (NativeShard.assembly ctx).channels.map RawChannel.name
      rw [source_name]
      rw [List.mem_cons,not_or]
      exact ⟨by decide,wordChannelFresh ctx⟩,old.unique_channel_names⟩
    verifier_channels := fun _ used => List.mem_cons_of_mem _ (old.verifier_channels used)
    tables_channels := by
      intro c listed ch used
      rcases List.mem_append.mp listed with prior | added
      · exact List.mem_cons_of_mem _ (old.tables_channels _ prior used)
      · exact extra_channels ctx c added used }

theorem appended : Ensemble.AppendedTables (OrderedGaps.assembly ctx) (assembly ctx) (extra ctx) := ⟨rfl,rfl⟩

theorem table_count : (assembly ctx).tables.length = 120 := by
  rw [(appended ctx).tables,List.length_append,OrderedGaps.table_count]
  rfl

end SP1Clean.Export.NativeShard.SpatialReads
