module

public import SP1Clean.Export.InstalledMutableHintQueue
import SP1Clean.Export.InstalledImmutableLedger
public import SP1Clean.Export.WriteObserverByteCapacity
public import SP1Clean.Export.WriteObservationReadBuild
public import SP1Clean.Export.WriteControlLedgers
public import SP1Clean.Export.WriteInstalledEffectJoins
public import SP1Clean.Export.WriteEndpointJoins
public import SP1Clean.Export.WritePermissionCapacity
public import SP1Clean.Export.WriteInstalledMetadata
public import SP1Clean.Export.WriteInstalledQueueTickets
public import SP1Clean.Proofs.Completeness.WriteStreamTerminal
public import SP1Clean.Proofs.Completeness.HintQueueFundedAllocations
public import SP1Clean.Proofs.Completeness.WriteSlicePlans

/-! # One native witness for guest reads, commitment banks and funded WRITE allocations

The queue seal rebases the last private pointer and timestamp to the canonical target token.
The chronological execution supplies the immutable reader counts, the final private
queue state, the outgoing walk and its seal, and every alignment plan requested by a
guest group. The fixed stream metadata table counts the actual hook dispatches and allocation
steps. The same execution supplies the original state bump, checkpoint padding, HINT_READ, both HINT_LEN
modes, HALT and the shared ENTER/VERIFY receiver. All nineteen observer tables have constructors.
The observer emits its complete Byte demand before installation of the original providers.
The remaining shared-channel and field-capacity proofs belong to the assembled witness.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics Machine TraceGen FormalModel.Shard WriteProbe AccessInventory Counted WriteSourceRegistry
open WriteEffects.Witness

variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}

private theorem public_read (pre : EnsembleWitness (preprocessing image source target final)) (ch : RawChannel SP1Field)
    (member : ch ∈ readProtocols) :
    (withPublicChecks pre).interactionsWith ch = pre.interactionsWith ch := by
  simp only [readProtocols,List.mem_cons,List.not_mem_nil,or_false] at member
  apply withPublicChecks_ledger
  · rcases member with rfl | rfl | rfl | rfl | rfl
    · exact readback_registered
    all_goals apply protocol_installed; simp [channels]
  · rcases member with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl

private theorem public_bank (pre : EnsembleWitness (preprocessing image source target final)) (d : Bool)
    (t : Table SP1Field) (atSlot : WriteMixedHostTables.InstalledAt pre (.bank d none) t) :
    (withPublicChecks pre).interactionsWith (HostCommitChip.stateChannel d).toRaw =
      pre.interactionsWith (HostCommitChip.stateChannel d).toRaw := by
  obtain ⟨actual,here,component,_⟩ := atSlot
  apply withPublicChecks_ledger
  · apply (preprocessing image source target final).tables_channels actual.component
      (EnsembleWitness.component_mem_tables_of_mem (List.mem_of_getElem? here))
    rw [component]
    exact List.mem_cons_self
  · cases d <;> exact of_decide_eq_true rfl

/-- The observer, including both public checks, retains the original supervisor header. -/
theorem joint_publicInput (w : EnsembleWitness (base image source target final)) (suffix : List (Table SP1Field))
    (registered : suffix.map Table.component = tables source target) :
    (withPublicChecks (build w suffix registered)).publicInput = w.publicInput :=
  (withPublicChecks_publicInput (build w suffix registered)).trans (build_publicInput w suffix registered)

/-- Exact padded demand for a buffer header, decoded word, classified request or placement handoff. -/
@[expose] def effectDemandHeight {entries : List Entry} (r : Fin 4) : Nat :=
  let calls := WitnessGeneration.demandHeight (inputs entries).packets.length
  let words := WitnessGeneration.demandHeight (WriteObservations.wordProbes (inputs entries).packets)
  [calls,words,calls,words][r.val]'r.isLt

attribute [local irreducible] base preprocessing assembly withSources WriteMixedSourceTables.ofExecution

/-- The observation compiler produces these rows and their typed read requests before
the Byte providers are counted. They can be installed against any original supervisor. -/
structure ObserverRows (source target : ExecutionSnapshot) (limits : ResourceLimits)
    (entries : List Entry) (suffix : List (Table SP1Field)) : Prop where
  /-- The suffix uses all nineteen components in verifier order. -/
  registered : suffix.map Table.component = tables source target
  /-- Every generated observer table satisfies its local row constraints and guarantees. -/
  checked : ∀ t ∈ suffix, t.Constraints ∧ t.Guarantees
  /-- Every physical Byte site is a reader and each active request is serviceable. -/
  byteReads : WriteByteConsumers.Reads (suffix.flatMap (·.interactionsWith Channels.byteChannel.toRaw))
  /-- The physical count includes all padded occurrences. -/
  byteCount : (suffix.flatMap (·.interactionsWith Channels.byteChannel.toRaw)).length = observerByteSites entries
  /-- The semantic shard limits bound the complete observer contribution. -/
  byteBound : observerByteSites entries ≤ observerByteBudget limits

/-- The original supervisor accepts a generated provider bank and installs the full
observer on its rows. The resulting receipts include independent physical counts
for the immutable HINT, permission, stream and request handoffs. -/
@[expose] noncomputable def ObservationInstallation {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (final : HostHintQueue.State SP1Field) (header : SP1PublicIO SP1Field)
    (packets : List WriteObservations.Packet) (entries : List Entry) (suffix : List (Table SP1Field))
    (registered : suffix.map Table.component = tables ctx.source ctx.target)
    (remaining : WriteMixedControlTables.Remaining ctx.image ctx.source ctx.target final) : Prop :=
  let fixed := WriteMixedControlTables.install release routed data remaining
  let w := WriteMixedSourceTables.ofExecution release routed final data hint header (WriteMixedHostTables.install release.1 data (WriteMixedFixedResources.install release routed data hint packets fixed)) packets
  let pre := build w suffix registered
  let full := withPublicChecks pre
  (∀ t ∈ full.tables.drop (installSources w).tables.length, t.Constraints ∧ t.Guarantees) ∧
  (∀ id, WriteMixedHostTables.InstalledAt pre id (WriteMixedHostTables.table release.1 data id)) ∧
  (∀ k, WriteMixedControlTables.InstalledAt pre k (WriteMixedControlTables.table release routed data k)) ∧
  (MixedHaltPadding.inputs ctx.source ctx.target).map (fun _ => (0 : BitVec 32)) ++ events.filterMap (hostExitAfter none) =
    [(SP1StateBoundary.haltCode ctx.source ctx.target).getD 0] ∧
  ControlLedgers full header events rows ∧
  (∀ d, CheckedLedger (full.interactionsWith (HostCommitChip.stateChannel d).toRaw) (WriteMixedHostTables.bankStateSites release.1 d)) ∧
  CheckedLedger (full.interactionsWith HostHintQueue.nodeChannel.toRaw) (InstalledAssembly.immutableNodeSites release.1 data entries) ∧
  CheckedLedger (full.interactionsWith HostHintQueue.wordChannel.toRaw) (InstalledAssembly.immutableWordSites release.1 data entries) ∧
  CheckedLedger (full.interactionsWith HintReadWordChip.stateChannel.toRaw)
    (2 * ((HintHandlers.readTable release.1 data).length + (HintHandlers.transferTable release.1 false data).length +
      (HintHandlers.transferTable release.1 true data).length)) ∧
  CheckedLedger (full.interactionsWith WritePermissionProvider.channel.toRaw) (WriteMixedPermissionLedger.occurrences events rows) ∧
  (∀ ch ∈ readProtocols, LogUpBalanced (full.interactionsWith ch)) ∧
  (∀ ch ∈ fundedProtocols, LogUpBalanced (full.interactionsWith ch) ∧
    (Balance.logUp (F := SP1Field)).fits (full.interactionsWith ch).length = true ∧ BalancedInteractions (full.interactionsWith ch)) ∧
  CheckedLedger (full.interactionsWith WriteEffects.queueEffectChannel.toRaw) (queueTicketSites entries) ∧
  CheckedLedger (full.interactionsWith WriteEffects.sliceChannel.toRaw)
    (WitnessGeneration.demandHeight (WriteObservations.wordProbes (inputs entries).packets) + 512) ∧
  CheckedLedger (full.interactionsWith HostHintSnapshot.channel.toRaw)
    (2 * (HostHintSnapshot.inventory (p := SP1Prime) ctx.target.host.io.hints).height + 2) ∧
  CheckedLedger (full.interactionsWith WriteEffects.recordChannel.toRaw)
    ((WriteEffects.streamTable (p := SP1Prime) ctx.source.host ctx.target.host).height +
      3 * WitnessGeneration.demandHeight (inputs entries).dispatches.length + WitnessGeneration.demandHeight (inputs entries).nodes.length) ∧
  (final = ctx.rebasedHintQueue →
    CheckedLedger (full.interactionsWith (HostHintQueue.stateChannel (p := SP1Prime)).toRaw)
      (mutableQueueSites (ctx := ctx) release.1 data entries)) ∧
  ∀ r : Fin 4, let ledger := full.interactionsWith (effectProtocols[r.val]'r.isLt)
    ledger.length = 2 * effectDemandHeight (entries := entries) r ∧ LogUpBalanced ledger ∧
      (Balance.logUp (F := SP1Field)).fits ledger.length = true ∧ BalancedInteractions ledger

/-- One release-encodable run supplies all nineteen native observer tables, the Memory and
commitment families, the private outgoing queue state and its immutable reader counts.
The complete slice and queue-walk ledgers keep their exact physical occurrence counts. -/
@[expose] noncomputable def ObservationAllocation {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (final : HostHintQueue.State SP1Field) (header : SP1PublicIO SP1Field) : Prop :=
    let release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      ⟨run.1.mono (InstalledAssembly.nativeBounds preset),run.2⟩
    let uses := HintQueueReaders.freshDemand release.1
    let hints := outgoingTables (ctx := ctx) release.1 data
    let close := WriteEffects.closeTable ctx.source ctx.target events data
    ∃ (rows : List MixedCompiledRow)
      (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows),
      ∃ packets, WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets ∧
      ∃ front : List (Table SP1Field), readFront? (WriteMixedSourceTables.compiledSource release routed data hint packets)
        (WriteBuffer.packetRows events packets) data = some front ∧ front.map Table.component = (tables ctx.source ctx.target).take 5 ∧
      ∃ (entries : List Entry) (collected : native? ctx.image ctx.source events uses.readers = some entries),
      let metadata := Metadata.table release.1 uses.readers collected data
      metadata.Constraints ∧ metadata.Guarantees ∧
      metadata.length = (WriteEffects.streamTable (p := SP1Prime) ctx.source.host ctx.target.host).height ∧
      ∃ s : SixTables entries ctx.source.host ctx.target.host, InstalledAssembly.MatchedWriteAllocation s data ∧ HintQueueReaders.AllocationReads s uses data ∧
        ∃ cap : EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host), cap.Realized data ∧
        ∃ plan : Table SP1Field, sliceTable? ctx.source.host ctx.target.host entries data = some plan ∧ plan.component = WriteEffects.planComponent ∧ plan.Constraints ∧ plan.Guarantees ∧ plan.length = 512 ∧
          (∀ t ∈ hints, t.Constraints ∧ t.Guarantees) ∧ close.Constraints ∧ close.Guarantees ∧
        let plans := [plan,close]
        let suffix := front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans
        ∃ observedRows : ObserverRows ctx.source ctx.target ctx.limits entries suffix,
          ∀ (remaining : WriteMixedControlTables.Remaining ctx.image ctx.source ctx.target final),
            ObservationInstallation (ctx := ctx) release routed data hint final header packets entries suffix observedRows.registered remaining

/-- Construct the mixed-execution tables and their shared physical ledgers from the chronological tape. -/
theorem compiled_observation_allocation {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    ∀ (final : HostHintQueue.State SP1Field) (header : SP1PublicIO SP1Field), ObservationAllocation run preset data hint final header := by
  intro final header
  unfold ObservationAllocation
  intro release uses hints close
  obtain ⟨rows,routed,packets,observed,requests,_,hc,hq,hp,hs,hw,madeFront,physical,frontGood,frontHeights,_,_,_,_,_,install⟩ := counted_packet_tables release data hint
  let generated := WriteMixedSourceTables.compiledSource release routed data hint packets
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  let sources := live (records generated)
  let front := [Counted.table (allocated sources requests) data hc, WriteProbe.table (probes sources requests) data hq,
    WritePacket.table (batch.map fun r => WritePacket.fromHeader r.span.header) data hp,
    WriteBuffer.spanTable (batch.map WriteBuffer.PacketRows.span) data hs, WriteBuffer.wordTable (batch.flatMap WriteBuffer.PacketRows.steps) data hw]
  obtain ⟨entries,collected,s,paid,installFunds⟩ := installed_funded_write_allocation run.1 preset data uses.readers.nodes uses.readers.words
  let readers := uses.readers
  obtain ⟨cap,realized⟩ := native_effect_tables release.1 readers collected data
  obtain ⟨other,built,_,seen,_⟩ := native_inputs release.1 readers
  cases Option.some.inj (collected.symm.trans built)
  obtain rfl := Option.some.inj (observed.symm.trans seen)
  have funding := HintQueueReaders.freshDemand_funded release.1 data collected s
  obtain ⟨plan,madePlan,planReg,planGood,planGuar,planSize,planCount,planSigned,planFit,planMatched⟩ :=
    native_slice_table release.1 readers collected s data
  obtain ⟨hintGood,hintMatch⟩ := outgoingTables_checked run.1 preset data
  obtain ⟨closeGood,closeGuar⟩ := WriteEffects.closeTable_valid release.1 data
  let metadata := Metadata.table release.1 readers collected data
  have md := Metadata.checked release.1 readers collected s cap data
  refine ⟨rows,routed,_,observed,front,madeFront,physical,entries,collected,md.constraints,md.guarantees,md.height,s,paid,funding,cap,realized,
    plan,madePlan,planReg,planGood,planGuar,planSize,hintGood,closeGood,closeGuar,?_⟩
  intro plans suffix
  have hh : hints.map Table.component = ((tables ctx.source ctx.target).drop 10).take 2 := rfl
  have hplans : plans.map Table.component = ((tables ctx.source ctx.target).drop 13).take 2 := by
    simp only [plans,List.map_cons,List.map_nil,planReg]; rfl
  let effects := effectMiddle cap data metadata
  have he : effects.map Table.component = ((tables ctx.source ctx.target).drop 5).take 4 := by
    simp only [effects,effectMiddle,List.map_cons,List.map_nil]; rfl
  have pfront : front.map Table.component = (tables ctx.source ctx.target).take 5 := physical
  have pe : (front ++ effects).map Table.component = (tables ctx.source ctx.target).take 9 := by
    rw [List.map_append,pfront,he]; rfl
  let tail := fundedSuffix s data effects hints plans
  have ptail : tail.map Table.component = (tables ctx.source ctx.target).drop 5 := by
    simp only [tail,fundedSuffix,List.map_append,he,hh,hplans]; rfl
  have reg : suffix.map Table.component = tables ctx.source ctx.target := by
    change (front ++ tail).map Table.component = _
    rw [List.map_append,pfront,ptail,List.take_append_drop]
  have plansGood : ∀ t ∈ plans, t.Constraints ∧ t.Guarantees := by
    intro t member
    rcases List.mem_cons.mp member with rfl | last
    · exact ⟨planGood,planGuar⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨closeGood,closeGuar⟩
  have suffixGood : ∀ t ∈ suffix, t.Constraints ∧ t.Guarantees := by
    intro t member
    rcases List.mem_append.mp member with first | rest
    · exact frontGood _ first
    · exact fundedSuffix_valid s data paid.toChecked effects hints plans
        (effectMiddle_valid cap data metadata realized ⟨md.constraints,md.guarantees⟩) hintGood plansGood t rest
  have byteCount := compiled_observer_byte_count ctx.image final cap s metadata data realized front hints plans frontHeights rfl rfl reg
  have byteBound := observerByteSites_le_budget run.1 (InstalledAssembly.nativeBounds preset) readers collected
  refine ⟨⟨reg, suffixGood, generated_byte_readers suffix reg suffixGood, byteCount, byteBound⟩, ?_⟩
  intro remaining
  unfold ObservationInstallation
  intro fixed w pre full
  obtain ⟨_,banks,bankPaid,readPaid⟩ := install final header (WriteMixedFixedResources.install release routed data hint (inputs entries).packets fixed) tail ptail
  have endpoints := installed_endpoint_ledgers w suffix reg (s.groups data) plan _ _ rfl rfl rfl rfl
  obtain ⟨nodeLedger,wordLedger,cursorLedger⟩ := installed_immutable_ledgers release routed data hint (inputs entries).packets header remaining
    suffix reg s rfl rfl rfl
  obtain ⟨_,nodePaid,wordPaid⟩ := InstalledAssembly.native_immutable_queue release.1 data collected s paid.toChecked
  refine ⟨installed_observer_rows w suffix reg suffixGood,banks,WriteMixedControlTables.installed_at release routed data hint _ header remaining suffix reg,
    MixedHaltPadding.receipt release.1.1.2,
    installed_control_ledgers release routed data hint _ header remaining suffix reg run.1 preset,
    ?_,nodeLedger ▸ nodePaid,wordLedger ▸ wordPaid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d
    change CheckedLedger ((withPublicChecks pre).interactionsWith _) _
    rw [public_bank pre d _ (banks (.bank d none))]
    exact bankPaid d
  · obtain ⟨size,fit,matched⟩ := HintHandlers.transfer_matches release.1 data
    rw [cursorLedger]
    exact ⟨size,HintHandlers.transfer_closed release.1 data,fit,matched⟩
  · exact WriteMixedPermissionLedger.public_checked release routed data hint (inputs entries).packets header fixed suffix reg run.1 preset
  · intro ch member
    change LogUpBalanced ((withPublicChecks pre).interactionsWith ch)
    rw [public_read pre ch member]
    exact readPaid ch member
  · have same : fundedSuffix s data (front ++ effects) hints plans = suffix := by
      simp only [suffix,fundedSuffix,effects,metadata,readers,List.append_assoc]
    have witness : withPublicChecks (build w (fundedSuffix s data (front ++ effects) hints plans)
        (fundedSuffix_registered s data (front ++ effects) hints plans pe hh hplans)) = full :=
      congrArg withPublicChecks (by congr 1)
    rw [← witness]
    exact installFunds w (front ++ effects) hints plans pe hh hplans
  · exact installed_queue_tickets release.1 readers collected data cap.dispatches s.openFit w suffix reg rfl rfl
  · change CheckedLedger ((withPublicChecks (build w suffix reg)).interactionsWith _) _
    rw [endpoints.1]
    exact ⟨planCount,planSigned,planFit,planMatched⟩
  · change CheckedLedger ((withPublicChecks (build w suffix reg)).interactionsWith _) _
    rw [endpoints.2]
    simpa only [outgoingTables,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hintMatch
  · change CheckedLedger ((withPublicChecks (build w suffix reg)).interactionsWith _) _
    rw [installed_metadata_ledger w suffix reg metadata _ (s.nodes data) rfl rfl rfl]
    exact ⟨md.count,md.signed,md.fits,md.matched⟩
  · intro atEnd
    subst final
    exact installed_mutable_queue (ctx := ctx) release routed data hint _ header remaining suffix reg readers collected s.openFit rfl rfl
  · obtain ⟨_,_,_,hspan,hword,hrequest,hoctets⟩ := realized
    exact installed_effect_joins w suffix reg _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl hspan hword hrequest hoctets

/-- Construct at the verifier's public header and the canonical outgoing hint token. -/
theorem native_observation_allocation {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    ObservationAllocation execution.1 preset data hint ctx.rebasedHintQueue ctx.header :=
  compiled_observation_allocation execution.1 preset data hint _ _

end SP1Clean.Export.WriteObservationAssembly
