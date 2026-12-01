import SP1Clean.Export.SpatialAllocationSeal

/-! # Fresh names for the installed peak resource checks

The existing registry contains fixed physical names and verifier or budget names
generated against the public context. The latter either keep their distinct
preferred name or end in an underscore. Neither case can shadow the suffix and boundary-payload roles.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Air.Flat Circuit Semantics Soundness TraceGen HostResources

private abbrev F := ZMod SP1Prime

/-- Roles introduced by the hint occupancy and complete payload extensions. -/
inductive NewName where
  | ticket | lookup | fixed | fresh
  | payloadContribution | payloadPrefix | payloadSummary | payloadCut | payloadRam | payloadHost

/-- Registered table or channel name for this extension role. -/
def NewName.text : NewName → String
  | .ticket => "sp1.native.hint_suffix_node"
  | .lookup => "sp1.native.hint_suffix_occupancy"
  | .fixed => "sp1.native.hint_suffix_occupancy.source"
  | .fresh => "sp1.native.hint_suffix_step"
  | .payloadContribution => "sp1.native.boundary_payload_contribution"
  | .payloadPrefix => "sp1.native.boundary_payload_prefix"
  | .payloadSummary => "sp1.native.boundary_payload_summary"
  | .payloadCut => "sp1.native.boundary_payload_cut"
  | .payloadRam => "sp1.native.boundary_payload_ram"
  | .payloadHost => "sp1.native.boundary_payload_host"

private theorem ending (n : NewName) : n.text.toList.getLast? ≠ some '_' := by cases n <;> decide

private theorem generated (n : NewName) (preferred : String) (registry : List String) (distinct : n.text ≠ preferred) :
    n.text ≠ VerifierChannel.freshName preferred registry := by
  unfold VerifierChannel.freshName
  split
  · intro eq
    apply ending n
    rw [eq]
    simp [List.replicate_succ']
  · exact distinct

private theorem verifier (n : NewName) (stem : String) (ens : Ensemble F SP1PublicIO) :
    n.text ≠ (VerifierChannel.channel stem ens).name := by
  intro eq
  apply ending n
  rw [eq]
  change (VerifierChannel.channelName stem ens).toList.getLast? = _
  simp [VerifierChannel.channelName,List.replicate_succ']

variable (ctx : InstalledAssembly.Context)

private theorem base_channels (n : NewName) : n.text ∉ (NativeShard.assembly ctx).channels.map RawChannel.name := by
  let final := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have prior := WriteSourceRegistry.fresh_of_registry ctx.image ctx.source ctx.target final n.text (ending n) (by
    simp only [HostLocalCore.registry,LocalCore.baseEnsemble,sp1Ensemble_channels,
      HostFinalMemory.sourceChannels,HostFinalMemory.receiptChannels,HostFinalMemory.externalChannels,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,StaticTable.channel,StaticTable.ofRows,
      MemorySnapshot.registerTable,ProgramImage.writePermissionTable,InitialMemoryLookup.membership,
      FinalRegisterValue.membership,Channel.toRaw_name]
    cases n <;> exact of_decide_eq_true rfl)
  simp only [NativeShard.assembly,ResourceEnsemble.install,CommitmentEnsemble.install,CommitmentEnsemble.withSource,
    NativeShard.observer,WriteObservationAssembly.native,WriteObservationAssembly.assembly,WriteObservationAssembly.withCursors,
    WriteObservationAssembly.preprocessing,PublicVerifier.install,ClosedVerifier.withInteractions,WriteSourceRegistry.channels_eq,
    List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨⟨⟨⟨by cases n <;> decide,by cases n <;> decide,prior⟩,verifier n _ _⟩,verifier n _ _⟩,verifier n _ _⟩

private theorem program_name (n : NewName) : n.text ≠ ProgramCounterInstallation.name (SpatialReads.assembly ctx) :=
  generated n _ _ (by cases n <;> decide)

private theorem charge_name (n : NewName) : n.text ≠ (HostResources.names ctx).charges :=
  generated n _ _ (by cases n <;> decide)

private theorem total_name (n : NewName) : n.text ≠ (HostResources.names ctx).totals :=
  generated n _ _ (by cases n <;> decide)

private theorem spatial_word_name :
    (WriteProbe.QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name = "sp1.native.write_source_words" := by
  simp only [WriteProbe.QuietOpening.source,ByteMemory.wordTable,StaticTable.ofRows]

/-- Fresh relative to the 62 physical channel names, including all public verifier channels. -/
theorem absent_channels (n : NewName) : n.text ∉ (withAllocationLimit ctx).channels.map RawChannel.name := by
  change n.text ∉ (HostResources.names ctx).totals :: (HostResources.names ctx).charges ::
    ProgramCounterInstallation.name (SpatialReads.assembly ctx) ::
    (WriteProbe.QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name ::
    (OrderedMemoryGap.channel (p := SP1Prime)).name :: (NativeShard.assembly ctx).channels.map RawChannel.name
  rw [spatial_word_name]
  simp only [List.mem_cons,not_or]
  exact ⟨total_name ctx n,charge_name ctx n,program_name ctx n,by cases n <;> decide,by cases n <;> decide,base_channels ctx n⟩

private theorem supervisor (image : ProgramImage) (initial target : ExecutionSnapshot) (last : HostHintQueue.State F) (n : NewName) :
    n.text ∉ (WriteSourceRegistry.base image initial target last).tables.map (·.circuit.name) := by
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
  cases n <;> exact of_decide_eq_true rfl

private theorem native_tables (n : NewName) : n.text ∉ (NativeShard.assembly ctx).tables.map (·.circuit.name) := by
  let final := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  rw [NativeShard.tables_eq,List.map_append,List.mem_append,not_or]
  refine ⟨?_,by cases n <;> exact of_decide_eq_true rfl⟩
  change n.text ∉ ((WriteSourceRegistry.withSources ctx.image ctx.source ctx.target final).tables ++
    WriteObservationAssembly.tables ctx.source ctx.target).map _
  rw [List.map_append,List.mem_append,not_or,WriteSourceRegistry.names_eq]
  exact ⟨supervisor _ _ _ _ n,by cases n <;> exact of_decide_eq_true rfl⟩

private theorem spatial_tables (n : NewName) : n.text ∉ (SpatialReads.assembly ctx).tables.map (·.circuit.name) := by
  change n.text ∉ ((OrderedGaps.assembly ctx).tables ++ SpatialReads.extra ctx).map _
  rw [List.map_append,List.mem_append,not_or]
  have added : (SpatialReads.extra ctx).map (·.circuit.name) =
      ["sp1.native.write_quiet_opening","sp1.native.write_source_words.provider"] := by
    change ["sp1.native.write_quiet_opening",(WriteProbe.QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name ++ ".provider"] = _
    rw [spatial_word_name]
    rfl
  refine ⟨?_,by rw [added]; cases n <;> decide⟩
  change n.text ∉ (_ ++ (NativeShard.assembly ctx).tables.drop 3).map _
  rw [List.map_append]
  change n.text ∉ (OrderedGaps.originalComponents ctx.source.sail.memorySnapshot).map (·.circuit.name) ++ _
  rw [← OrderedGaps.original_prefix,← List.map_append,List.take_append_drop]
  exact native_tables ctx n

private theorem avoid_set {α : Type} {x v : α} {xs : List α} (i : ℕ) (old : x ∉ xs) (diff : x ≠ v) : x ∉ xs.set i v := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons a tail ih =>
    cases i <;> simp_all

private theorem event_tables (n : NewName) : n.text ∉ (withEventCounter ctx).tables.map (·.circuit.name) := by
  change n.text ∉ (((SpatialReads.assembly ctx).tables.set 6 _ ++ [_]).map _)
  rw [List.map_append,List.mem_append,not_or,List.map_set]
  exact ⟨avoid_set _ (spatial_tables ctx n) (by cases n <;> exact of_decide_eq_true rfl),
    fun mem => program_name ctx n (List.mem_singleton.mp mem)⟩

/-- Fresh relative to every physical component, including all three generated budget tables. -/
theorem absent_tables (n : NewName) : n.text ∉ (withAllocationLimit ctx).tables.map (·.circuit.name) := by
  change n.text ∉ (((((withEventCounter ctx).tables.set 106 _ ++ [_,_]).set 63 _).set 109 _).map _)
  rw [List.map_set,List.map_set,List.map_append,List.map_set]
  apply avoid_set _ _ (by cases n <;> exact of_decide_eq_true rfl)
  apply avoid_set _ _ (by cases n <;> exact of_decide_eq_true rfl)
  rw [List.mem_append,not_or]
  refine ⟨avoid_set _ (event_tables ctx n) (by cases n <;> exact of_decide_eq_true rfl),?_⟩
  change n.text ∉ [(HostResources.names ctx).charges,(HostResources.names ctx).totals]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨charge_name ctx n,total_name ctx n⟩

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
