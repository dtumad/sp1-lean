module

import SP1Clean.Export.FixedImageCapacity
public import SP1Clean.Export.SpatialObserverFunding
import SP1Clean.Soundness.HostFinalMemoryDeclarations
import ToClean.Air.TableEvaluation

/-! # Funding writable-interval membership on the spatial witness

The permission guard reads one image interval per physical row. The fixed interval
table supplies the occurrence count of each selected row, including repeated bytes.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.SpatialPermissionMembership
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard WitnessGeneration
open WriteSourceRegistry WriteObservationAssembly WriteMixedSourceTables WriteProbe.AccessInventory

/-- The static permission lookup for this image. The dynamic provider channel
carries a separate ledger. -/
abbrev tableChannel (image : ProgramImage) := (image.writePermissionTable (p := SP1Prime)).channel.toRaw

private theorem tableChannel_name (image : ProgramImage) : (tableChannel image).name = "sp1.native.write_permission" := by
  simp [tableChannel,ProgramImage.writePermissionTable,StaticTable.ofRows,StaticTable.channel,circuit_norm]

/-- The two independently padded native table heights count every physical membership site. -/
@[expose] def sites (image : ProgramImage) (events : List ExecutionEvent) (rows : List MixedCompiledRow) : Nat :=
  demandHeight (MixedPermissionDemand.bytes events rows).length + (image.writePermissionTable (p := SP1Prime)).height

private theorem guard_width (image : ProgramImage) :
    (WritePermissionProvider.component (p := SP1Prime) image).channelWidth (tableChannel image) = 1 := by
  classical
  change ((WritePermissionProvider.component (p := SP1Prime) image).operations.interactionsWith (tableChannel image)).length = 1
  rw [Operations.interactionsWith,Component.interactions_eq]
  let c := WritePermissionProvider.component (p := SP1Prime) image
  let v := c.rowInputVar
  let off := c.rowOffset
  change (((Guarded.main (WritePermissionProvider.activeCircuit image) (WritePermissionProvider.guard_supported image) v).operations off).interactions.filter _).length = 1
  erw [Guarded.main_interactions (WritePermissionProvider.activeCircuit (p := SP1Prime) image) (WritePermissionProvider.guard_supported image) v off]
  change ((((WritePermissionProvider.activeMain image v.1).operations off).interactions.map _).filter _).length = 1
  erw [WritePermissionProvider.activeMain_interactions image v.1 off]
  have different : (WritePermissionProvider.channel (p := SP1Prime)).toRaw ≠ tableChannel image :=
    ne_of_apply_ne RawChannel.name (by rw [tableChannel_name]; decide)
  simp only [List.map_cons,List.map_nil,List.filter_cons,List.filter_nil]
  simp [AbstractInteraction.guard,ChannelInteraction.toRaw,Channel.pulled,Channel.pushed,different]

/-- The actual guard and counted immutable interval provider fit the release field and
cancel in physical order on every message. -/
theorem generated {limits : ResourceLimits} {image : ProgramImage} {source target : ExecutionSnapshot}
    {events : List ExecutionEvent} (execution : AdmissibleExecution limits SP1Prime image source target events)
    (preset : limits.LE InstalledAssembly.fixedProviderPreset) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) :
    let run := execution.mono (InstalledAssembly.nativeBounds preset)
    let guard := MixedPermissionDemand.guardTable run routed data
    let provider := MixedPermissionDemand.membershipTable run routed data
    CheckedLedger (guard.interactionsWith (tableChannel image) ++ provider.interactionsWith (tableChannel image)) (sites image events rows) := by
  intro run guard provider
  have old := MixedPermissionDemand.membership_funded run routed data
  have fixed := fixedPermission_occurrences image provider rfl
  have dynamic : (guard.interactionsWith (tableChannel image)).length = demandHeight (MixedPermissionDemand.bytes events rows).length := by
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

private def uses (c : Component SP1Field) : Bool :=
  (c.circuit.channels.map RawChannel.name).contains "sp1.native.write_permission"

private theorem absent (image : ProgramImage) {c : Component SP1Field} (off : uses c = false) :
    tableChannel image ∉ c.circuit.channels := by
  intro member
  have named := List.mem_map_of_mem (f := RawChannel.name) member
  rw [tableChannel_name] at named
  exact Bool.false_ne_true (off.symm.trans (List.contains_iff_mem.mpr named))

private def slot (image : ProgramImage) (source target : ExecutionSnapshot) (finish : HostHintQueue.State SP1Field) (fixed : Bool) :=
  TableSlot.ofGetElem? (WriteMixedFixedResources.registered_at image source target finish (.permission fixed))

variable {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}

private theorem outsideCore (image : ProgramImage) (source : ExecutionSnapshot) :
    tableChannel image ∉ (LocalCore.baseEnsemble (p := SP1Prime) image source).channels := by
  intro used
  have names := List.mem_map_of_mem (f := RawChannel.name) used
  rw [tableChannel_name] at names
  simp [LocalCore.baseEnsemble,sp1Ensemble_channels,MemorySnapshot.registerTable,OrderedBoundary.channel,
    StaticTable.channel,StaticTable.ofRows,InitialMemoryLookup.membership,SnapshotMemoryEnsemble.channelName,
    OrderedFinalProvider.channelName,circuit_norm] at names
  repeat' first | apply Or.elim names <;> intro names
  all_goals exact absurd names (by decide)

private theorem verifier (w : EnsembleWitness (base image source target finish)) :
    w.verifierInteractionsWith (tableChannel image) = [] := by
  have registered : tableChannel image ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let old := HostFinalMemory.Installed (p := SP1Prime) image source target finish
  have known : tableChannel image ∈ old.channels := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ registered))
  have away (ch : RawChannel SP1Field) (different : "sp1.native.write_permission" ≠ ch.name) : tableChannel image ≠ ch :=
    ne_of_apply_ne RawChannel.name ((tableChannel_name image).symm ▸ different)
  change (HostObserved.ensemble image source target finish).verifierOperations.interactionValuesWith (tableChannel image) _ = []
  rw [HostObserved.verifier_interactions,ite_eq_right (away _ (by decide)),List.append_nil]
  change ((SailBoundary.checker source target).install old).verifierOperations.interactionValuesWith (tableChannel image) _ = []
  rw [PublicVerifier.install_verifier_interactions_of_mem _ _ _ _ known]
  apply HostFinalMemory.verifier_silent registered _ _ (away _ (by decide))
  · exact outsideCore image source
  · apply HostHintQueueBoundary.boundary_silent
    all_goals exact away _ (by decide)

attribute [local irreducible] base HostLocalCore.tables LocalCore.tables

private theorem table_silent {c : Component SP1Field} {i : ℕ} (location : (base image source target finish).tables[i]? = some c)
    (ng : i ≠ 61) (nf : i ≠ 62) : tableChannel image ∉ c.circuit.channels := by
  have quiet (k : Component SP1Field) (ok : uses k = false) : tableChannel image ∉ k.circuit.channels := absent image ok
  by_cases early : i < 61
  · rcases local_slot_cases image source target finish early location with
      ⟨id, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | old
    · cases id <;> exact quiet _ rfl
    · exact quiet _ rfl
    · exact quiet _ rfl
    · exact quiet _ rfl
    · exact quiet _ rfl
    · exact fun used => outsideCore image source
        ((LocalCore.baseEnsemble (p := SP1Prime) image source).tables_channels c
          (List.mem_of_getElem? old) used)
  by_cases host : i < 94
  · rw [host_at _ _ _ _ i (by omega) host] at location
    have silent : (HostTableRegistry.auxiliary (p := SP1Prime) source.host.io.hints []).all
        (fun c => !uses c) = true := by rfl
    exact quiet _ (by simpa using List.all_eq_true.mp silent c (List.mem_of_getElem? location))
  have mem := target_check_member image source target finish location (by omega)
  have silent : (FinalMemoryChecks.checkTables (p := SP1Prime) target.sail.memorySnapshot).all (fun c => !uses c) = true := by
    rfl
  exact quiet _ (by simpa using List.all_eq_true.mp silent c mem)

private theorem supervisor (w : EnsembleWitness (base image source target finish)) :
    w.interactionsWith (tableChannel image) = ((slot image source target finish false).table w).interactionsWith (tableChannel image) ++
      ((slot image source target finish true).table w).interactionsWith (tableChannel image) := by
  apply TableSlot.pair_ledger _ _ (by change 61 < 62; decide) _ _ (verifier w)
  intro j ng nf
  exact table_silent (List.getElem?_eq_getElem j.isLt) ng nf

variable {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (header : SP1PublicIO SP1Field) (bank : WriteMixedControlTables.Remaining image source target finish)

/-- The actual original supervisor installed duplicate-preserving interval counts and
canonical guard inputs at positions 62 and 61 respectively. -/
theorem supervisor_ledger :
    let w := WriteGeneratedByteClients.supervisor run routed finish data hint header packets bank
    w.interactionsWith (tableChannel image) = (MixedPermissionDemand.guardTable run.1 routed data).interactionsWith (tableChannel image) ++
      (MixedPermissionDemand.membershipTable run.1 routed data).interactionsWith (tableChannel image) := by
  intro w
  let remaining := WriteMixedControlTables.install run routed data bank
  have one (fixed : Bool) :
      ((slot image source target finish fixed).table w).interactionsWith (tableChannel image) =
        (WriteMixedFixedResources.table run routed data hint packets (.permission fixed)).interactionsWith (tableChannel image) := by
    let chosen := slot image source target finish fixed
    have actual := WriteMixedFixedResources.original_arrays run routed data hint packets header remaining (.permission fixed)
    change (w.tables.map Table.table)[chosen.index.val]? = some _ at actual
    rw [chosen.rows_lookup w] at actual
    apply Table.interactionsWith_eq_of_rows _ _ _ (Option.some.inj actual)
    apply congrArg (fun c : Component SP1Field => c.operations.interactionsWith (tableChannel image))
    exact (chosen.table_component w).trans (WriteMixedFixedResources.table_component ..).symm
  exact (supervisor w).trans (congrArg₂ (· ++ ·) (one false) (one true))

end SP1Clean.Export.SpatialPermissionMembership

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard WriteProbe WriteSourceRegistry
open WriteObservationAssembly
open SpatialPermissionMembership (tableChannel)

private theorem memberScope (ctx : InstalledAssembly.Context) : RetainedLedger ctx (tableChannel ctx.image) where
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
  gap := ne_of_apply_ne RawChannel.name (by rw [SpatialPermissionMembership.tableChannel_name]; decide)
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
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table SP1Field)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (block added : List (Table SP1Field)) (roles extraRows) :
    let bounds := InstalledAssembly.nativeBounds preset
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    CheckedLedger (full.interactionsWith (tableChannel ctx.image))
      (SpatialPermissionMembership.sites ctx.image events rows) ∧
      ∀ typed, CheckedLedger ((ByteFunding.replace ctx full typed).interactionsWith (tableChannel ctx.image))
        (SpatialPermissionMembership.sites ctx.image events rows) := by
  intro bounds run initial ordered spatial event full
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  let w := WriteGeneratedByteClients.supervisor run routed ctx.rebasedHintQueue data hint ctx.header packets bank
  have seen : tableChannel ctx.image ∈ (observer ctx).channels := List.mem_of_getElem? (i := 22) rfl
  have name : (tableChannel ctx.image).name = "sp1.native.write_permission" :=
    SpatialPermissionMembership.tableChannel_name ctx.image
  have nonByte : tableChannel ctx.image ≠ (Channels.byteChannel (p := SP1Prime)).toRaw :=
    ne_of_apply_ne RawChannel.name (by rw [name]; decide)
  have retained := (memberScope ctx).compiler_ledger routed data hint packets execution bounds prepared seen
    (ne_of_apply_ne RawChannel.name (by rw [name]; decide)) nonByte block added roles extraRows
  have original : tableChannel ctx.image ∈ (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue).channels :=
    List.mem_of_getElem? (i := 2) rfl
  have shape : full.interactionsWith (tableChannel ctx.image) = w.interactionsWith (tableChannel ctx.image) :=
    retained.1.trans (public_original_ledger w suffix prepared.registered _ original
      (ne_of_apply_ne RawChannel.name (by rw [name]; decide)) (by rw [name]; exact of_decide_eq_true rfl)
      (by rw [name]; decide))
  have paid : CheckedLedger (full.interactionsWith (tableChannel ctx.image))
      (SpatialPermissionMembership.sites ctx.image events rows) := by
    rw [shape,SpatialPermissionMembership.supervisor_ledger run routed data hint packets ctx.header bank]
    exact SpatialPermissionMembership.generated execution.1.1 preset routed data
  exact ⟨paid,fun typed => (ByteFunding.other_ledger ctx full typed _ nonByte).symm ▸ paid⟩

end SP1Clean.Export.NativeShard.SpatialReads
