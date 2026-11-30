import SP1Clean.Export.FixedImageCapacity
import SP1Clean.Export.SpatialObserverFunding

/-! # Funding writable-interval membership on the spatial witness

The permission guard reads one image interval per physical row. The fixed interval
table supplies the occurrence count of each selected row, including repeated bytes.
-/

namespace SP1Clean.Export.SpatialPermissionMembership
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard WitnessGeneration
open WriteSourceRegistry WriteObservationAssembly WriteMixedSourceTables WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime
private abbrev bus (image : ProgramImage) := (image.writePermissionTable (p := SP1Prime)).channel.toRaw

private theorem bus_name (image : ProgramImage) : (bus image).name = "sp1.native.write_permission" := by
  simp [bus,ProgramImage.writePermissionTable,StaticTable.ofRows,StaticTable.channel,circuit_norm]

/-- The two independently padded native table heights count every physical membership site. -/
def sites (image : ProgramImage) (events : List ExecutionEvent) (rows : List MixedCompiledRow) : Nat :=
  demandHeight (MixedPermissionDemand.bytes events rows).length + (image.writePermissionTable (p := SP1Prime)).height

private theorem guard_width (image : ProgramImage) :
    (WritePermissionProvider.component (p := SP1Prime) image).channelWidth (bus image) = 1 := by
  classical
  change ((WritePermissionProvider.component (p := SP1Prime) image).operations.interactionsWith (bus image)).length = 1
  rw [Operations.interactionsWith,Component.interactions_eq]
  let c := WritePermissionProvider.component (p := SP1Prime) image
  let v := c.rowInputVar
  let off := c.rowOffset
  change (((Guarded.main (WritePermissionProvider.activeCircuit image) (WritePermissionProvider.guard_supported image) v).operations off).interactions.filter _).length = 1
  erw [Guarded.main_interactions (WritePermissionProvider.activeCircuit (p := SP1Prime) image) (WritePermissionProvider.guard_supported image) v off]
  change ((((WritePermissionProvider.activeMain image v.1).operations off).interactions.map _).filter _).length = 1
  erw [WritePermissionProvider.activeMain_interactions image v.1 off]
  have different : (WritePermissionProvider.channel (p := SP1Prime)).toRaw ≠ bus image :=
    ne_of_apply_ne RawChannel.name (by rw [bus_name]; decide)
  simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil]
  simp [AbstractInteraction.guard,ChannelInteraction.toRaw,Channel.pulled,Channel.pushed,different]

/-- The actual guard and counted immutable interval provider fit the release field and
cancel in physical order on every message. -/
theorem generated {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (execution : AdmissibleExecution limits SP1Prime image source target events)
    (preset : limits.LE InstalledAssembly.fixedProviderPreset) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData F) :
    let run := execution.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)
    let guard := MixedPermissionDemand.guardTable run routed data
    let provider := MixedPermissionDemand.membershipTable run routed data
    CheckedLedger (guard.interactionsWith (bus image) ++ provider.interactionsWith (bus image)) (sites image events rows) := by
  intro run guard provider
  have old := MixedPermissionDemand.membership_funded run routed data
  have fixed := fixedPermission_occurrences image provider rfl
  have dynamic : (guard.interactionsWith (bus image)).length = demandHeight (MixedPermissionDemand.bytes events rows).length := by
    rw [Table.interactionsWith_length]
    have height : guard.length = demandHeight (MixedPermissionDemand.bytes events rows).length := by
      simp only [guard,MixedPermissionDemand.guardTable,PermissionTables.table,Table.ofInputs,
        Table.length,Table.build]
      erw [List.length_map,guardedRows_length,PermissionTables.inputs,List.length_map]
    rw [height,show guard.component = WritePermissionProvider.component image from rfl,guard_width,Nat.mul_one]
  have fixedBound := (execution.fixed_image_headroom (show limits.boundaryBytes ≤ 2^29 + 124 from preset.2.2.2.2.2.2.2.2.2.1)).2.1
  have total := MixedPermissionDemand.byte_count execution routed
  have maxEvents : limits.events ≤ 2^21 := preset.1
  have maxBytes : limits.writeBytes ≤ 2^24 := preset.2.2.2.1
  have small : demandHeight (MixedPermissionDemand.bytes events rows).length ≤ 2^25 := demandHeight_le_pow (by omega)
  apply CheckedLedger.of_size_lt
  · exact (List.length_append).trans (congrArg₂ (· + ·) dynamic fixed)
  · unfold sites
    exact (Nat.add_le_add small fixedBound).trans_lt (by decide)
  · intro msg
    rw [balanceOf_append,add_comm,← balanceOf_append]
    exact old.2.2.2 msg

private def uses (c : Component F) : Bool :=
  (c.circuit.channels.map RawChannel.name).contains "sp1.native.write_permission"

private theorem absent (image : ProgramImage) {c : Component F} (off : uses c = false) :
    bus image ∉ c.circuit.channels := by
  intro member
  have named := List.mem_map_of_mem (f := RawChannel.name) member
  rw [bus_name] at named
  exact Bool.false_ne_true (off.symm.trans (List.contains_iff_mem.mpr named))

private def slot (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State F) (fixed : Bool) :=
  TableSlot.ofGetElem? (WriteMixedFixedResources.registered_at image source target finish (.permission fixed))

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State F}

private theorem outsideCore (image : ProgramImage) (source : ExecutionSnapshot) :
    bus image ∉ (LocalCore.baseEnsemble (p := SP1Prime) image source).channels := by
  intro used
  have names := List.mem_map_of_mem (f := RawChannel.name) used
  rw [bus_name] at names
  simp [LocalCore.baseEnsemble,sp1Ensemble_channels,MemorySnapshot.registerTable,OrderedBoundary.channel,
    StaticTable.channel,StaticTable.ofRows,InitialMemoryLookup.membership,SnapshotMemoryEnsemble.channelName,
    OrderedFinalProvider.channelName,circuit_norm] at names
  repeat' first | apply Or.elim names <;> intro names
  all_goals exact absurd names (by decide)

private theorem verifier (w : EnsembleWitness (base image source target finish)) :
    w.verifierInteractionsWith (bus image) = [] := by
  have registered : bus image ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let old := HostFinalMemory.Installed (p := SP1Prime) image source target finish
  have known : bus image ∈ old.channels := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ registered))
  have away (ch : RawChannel F) (different : "sp1.native.write_permission" ≠ ch.name) : bus image ≠ ch :=
    ne_of_apply_ne RawChannel.name ((bus_name image).symm ▸ different)
  change (HostObserved.ensemble image source target finish).verifierOperations.interactionValuesWith (bus image) _ = []
  rw [HostObserved.verifier_interactions,ite_eq_right (away _ (by decide)),List.append_nil]
  change ((SailBoundary.checker source target).install old).verifierOperations.interactionValuesWith (bus image) _ = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ known]
  apply HostFinalMemory.verifier_silent registered _ _ (away _ (by decide))
  · exact outsideCore image source
  · apply HostHintQueueBoundary.boundary_silent
    all_goals exact away _ (by decide)

private abbrev hostTables (source : ExecutionSnapshot) :=
  (HostHintReadHandoff.receiver (p := SP1Prime) :: HostCallReceivers.available).map (·.component) ++
    (HostHintReadHandoff.wordResources ++ HostHintReadLocal.sourceResources source.host.io.hints)

attribute [local irreducible] base HostLocalCore.tables LocalCore.tables

private theorem table_silent {c : Component F} {i : ℕ} (location : (base image source target finish).tables[i]? = some c)
    (ng : i ≠ 61) (nf : i ≠ 62) : bus image ∉ c.circuit.channels := by
  have max := (List.getElem?_eq_some_iff.mp location).1
  rw [base_length] at max
  have quiet (k : Component F) (ok : uses k = false) : bus image ∉ k.circuit.channels := absent image ok
  by_cases instructions : 7 ≤ i ∧ i < 32
  · let j : Fin InstructionChipId.all.length := ⟨i-7,by change i-7 < 25; omega⟩
    let id := InstructionChipId.all[j.val]
    have pos : position (.ordinary id) = i := by
      change 7 + InstructionChipId.all.idxOf InstructionChipId.all[j.val] = i
      rw [InstructionChipId.all_nodup.idxOf_getElem j]
      dsimp only [j]; omega
    have reg := original_at image source target finish (.ordinary id)
    rw [pos,location] at reg
    rw [Option.some.inj reg]
    cases id <;> exact quiet _ rfl
  by_cases ordinary : i < 61
  · by_cases special : i = 3 ∨ i = 4 ∨ i = 57 ∨ i = 58
    · rcases special with rfl | rfl | rfl | rfl
      · rw [show (base image source target finish).tables[3]? = _ from original_at image source target finish (.finalizer false)] at location
        cases Option.some.inj location; exact quiet _ rfl
      · rw [show (base image source target finish).tables[4]? = _ from original_at image source target finish (.finalizer true)] at location
        cases Option.some.inj location; exact quiet _ rfl
      · rw [halt_at] at location
        cases Option.some.inj location; exact quiet _ rfl
      · rw [show (base image source target finish).tables[58]? = _ from original_at image source target finish (.host .ecall)] at location
        cases Option.some.inj location; exact quiet _ rfl
    rw [retained_core_at _ _ _ _ i ordinary (by omega) (by omega) (by omega) (by omega) (by omega)] at location
    exact fun used => outsideCore image source
      ((LocalCore.baseEnsemble (p := SP1Prime) image source).tables_channels c (List.mem_of_getElem? location) used)
  by_cases host : i < 94
  · rw [retained_at _ _ _ _ i (by omega) host (by omega),HostFinalMemory.beforeChecks,HostLocalCore.tables,
      List.getElem?_append_right (by rw [List.length_set,ProtectedLocalCore.tables_length]; omega),List.length_set,ProtectedLocalCore.tables_length] at location
    change (hostTables source)[i-63]? = some c at location
    have silent : (hostTables source).all (fun c => !uses c) = true := by rfl
    exact quiet _ (by simpa using List.all_eq_true.mp silent c (List.mem_of_getElem? location))
  let j : Fin 4 := ⟨i-94,by omega⟩
  rw [show i = 94+j.val by dsimp only [j]; omega,target_check_at] at location
  have mem := List.mem_of_getElem? location
  have silent : (FinalMemoryChecks.checkTables (p := SP1Prime) target.sail.memorySnapshot).all (fun c => !uses c) = true := by
    rfl
  exact quiet _ (by simpa using List.all_eq_true.mp silent c mem)

private theorem supervisor (w : EnsembleWitness (base image source target finish)) :
    w.interactionsWith (bus image) = ((slot image source target finish false).table w).interactionsWith (bus image) ++
      ((slot image source target finish true).table w).interactionsWith (bus image) := by
  apply TableSlot.pair_ledger _ _ (by change 61 < 62; decide) _ _ (verifier w)
  intro j ng nf
  exact table_silent (List.getElem?_eq_getElem j.isLt) ng nf

variable {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (header : SP1PublicIO F) (bank : WriteMixedControlTables.Remaining image source target finish)

/-- The actual original supervisor installed duplicate-preserving interval counts and
canonical guard inputs at positions 62 and 61 respectively. -/
theorem supervisor_ledger :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    w.interactionsWith (bus image) = (MixedPermissionDemand.guardTable run.1 routed data).interactionsWith (bus image) ++
      (MixedPermissionDemand.membershipTable run.1 routed data).interactionsWith (bus image) := by
  intro w
  let remaining := WriteMixedControlTables.install run routed data bank
  have one (fixed : Bool) :
      ((slot image source target finish fixed).table w).interactionsWith (bus image) =
        (WriteMixedFixedResources.table run routed data hint packets (.permission fixed)).interactionsWith (bus image) := by
    let chosen := slot image source target finish fixed
    have actual := WriteMixedFixedResources.original_arrays run routed data hint packets header remaining (.permission fixed)
    have inside : chosen.index.val < w.tables.length := w.same_length ▸ chosen.index.isLt
    change (w.tables.map Table.table)[chosen.index.val]? = some _ at actual
    rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at actual
    apply Table.interactionsWith_eq_of_rows _ _ _ (Option.some.inj actual)
    apply congrArg (fun c : Component F => c.operations.interactionsWith (bus image))
    exact (chosen.table_component w).trans (WriteMixedFixedResources.table_component ..).symm
  exact (supervisor w).trans (congrArg₂ (· ++ ·) (one false) (one true))

end SP1Clean.Export.SpatialPermissionMembership

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard WriteProbe WriteSourceRegistry
open WriteObservationAssembly
private abbrev F := ZMod SP1Prime
private abbrev permission (ctx : InstalledAssembly.Context) := (ctx.image.writePermissionTable (p := SP1Prime)).channel.toRaw
private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

private theorem memberScope (ctx : InstalledAssembly.Context) : RetainedLedger ctx (permission ctx) where
  original id := by
    cases id <;> apply SpatialPermissionMembership.absent
    case registers =>
      change ((ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name :: _).contains _ = false
      rw [MemorySnapshot.registerTable]
      rfl
    all_goals rfl
  finals c used := by
    simp only [OrderedGaps.finalComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> apply SpatialPermissionMembership.absent <;> rfl
  gap := ne_of_apply_ne RawChannel.name (by rw [SpatialPermissionMembership.bus_name]; decide)
  clients role ram := by
    cases role <;> cases ram <;> apply SpatialPermissionMembership.absent
    all_goals first | rfl | change [(ctx.source.sail.memorySnapshot.registerTable (p := SP1Prime)).name].contains _ = false
    rw [MemorySnapshot.registerTable]
    rfl
  packet c used := by
    simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> apply SpatialPermissionMembership.absent <;> rfl
  added c used := by
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> apply SpatialPermissionMembership.absent
    all_goals
      change ((QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _).contains _ = false
      rw [QuietOpening.source,ByteMemory.wordTable]
      rfl

/-- Complete physical writable-interval membership, including the immutable image height
and every padded guard row of the genuine release execution. -/
theorem compiled_permission_membership {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (block added : List (Table F)) (roles extraRows) :
    let bounds := preset.trans InstalledAssembly.fixedProviderPreset_le_native
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨execution.1.1.mono bounds,execution.1.2⟩
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith (permission ctx)) (SpatialPermissionMembership.sites ctx.image events rows) ∧
      ∀ typed, CheckedLedger ((ByteFunding.replace ctx full typed).interactionsWith (permission ctx))
        (SpatialPermissionMembership.sites ctx.image events rows) := by
  intro bounds run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let w := WriteGeneratedByteClients.supervisor run routed (last ctx) data hint ctx.header packets bank
  have seen : permission ctx ∈ (observer ctx).channels := List.mem_of_getElem? (i := 22) rfl
  have name : (permission ctx).name = "sp1.native.write_permission" := SpatialPermissionMembership.bus_name ctx.image
  have nonByte : permission ctx ≠ (Channels.byteChannel (p := SP1Prime)).toRaw :=
    ne_of_apply_ne RawChannel.name (by rw [name]; decide)
  have retained := (memberScope ctx).compiler_ledger routed data hint packets execution bounds prepared seen
    (ne_of_apply_ne RawChannel.name (by rw [name]; decide)) nonByte block added roles extraRows
  have original : permission ctx ∈ (base ctx.image ctx.source ctx.target (last ctx)).channels := List.mem_of_getElem? (i := 2) rfl
  have shape : full.interactionsWith (permission ctx) = w.interactionsWith (permission ctx) := retained.1.trans
    (public_original_ledger w suffix prepared.registered _ original
      (ne_of_apply_ne RawChannel.name (by rw [name]; decide)) (by rw [name]; exact of_decide_eq_true rfl)
      (by rw [name]; decide))
  have paid : CheckedLedger (full.interactionsWith (permission ctx)) (SpatialPermissionMembership.sites ctx.image events rows) := by
    rw [shape,SpatialPermissionMembership.supervisor_ledger run routed data hint packets ctx.header bank]
    exact SpatialPermissionMembership.generated execution.1.1 preset routed data
  exact ⟨paid,fun typed => (ByteFunding.other_ledger ctx full typed _ nonByte).symm ▸ paid⟩

end SP1Clean.Export.NativeShard.SpatialReads
