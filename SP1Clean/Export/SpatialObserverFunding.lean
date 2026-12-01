import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialRetainedProtocols

/-! # Funding the retained observer protocols on the spatial witness

The original observer accepts the very Byte bank constructed from its physical reader
inventory. The immutable declaration, spatial replacement, both resource counters and
new Byte bank preserve the full ledgers of its retained HINT and host protocols.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteObservationAssembly WriteEffects.Witness WriteProbe
private abbrev F := ZMod SP1Prime

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

/-- Independent scheduled occurrence count when the original release constructor proves one.
The four allocation protocols have bounds on their complete physical ledgers. -/
noncomputable def RetainedProtocol.sites (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (rows : List MixedCompiledRow) (data : ProverData F) (entries : List Entry) : RetainedProtocol → Option Nat
  | .hintNode => some (InstalledAssembly.immutableNodeSites run data entries)
  | .hintWord => some (InstalledAssembly.immutableWordSites run data entries)
  | .hintState => some (mutableQueueSites (ctx := ctx) run data entries)
  | .hintTransfer => some (2 * ((HintHandlers.readTable run data).length + (HintHandlers.transferTable run false data).length +
      (HintHandlers.transferTable run true data).length))
  | .permission => some (WriteMixedPermissionLedger.occurrences events rows)
  | .hostExit => some (1 + (ControlHandlers.haltRows events).length)
  | .queueTicket => some (queueTicketSites entries)
  | .slice => some (WitnessGeneration.demandHeight (WriteObservations.wordProbes (inputs entries).packets) + 512)
  | .hintSnapshot => some (2 * (HostHintSnapshot.inventory (p := SP1Prime) ctx.target.host.io.hints).height + 2)
  | .record => some ((WriteEffects.streamTable (p := SP1Prime) ctx.source.host ctx.target.host).height +
      3 * WitnessGeneration.demandHeight (inputs entries).dispatches.length + WitnessGeneration.demandHeight (inputs entries).nodes.length)
  | .request => some (2 * effectDemandHeight (entries := entries) 2)
  | .octets => some (2 * effectDemandHeight (entries := entries) 3)
  | .commit d => some (WriteMixedHostTables.bankStateSites run d)
  | .block | .allocationCursor | .contents | .wordCursor => none

/-- Fit, matching and signed balance on the full physical ledger, with the separately
scheduled size for the protocols whose allocator also supplies an exact count. -/
structure RetainedProtocol.Funded (k : RetainedProtocol) (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (rows : List MixedCompiledRow) (data : ProverData F) (entries : List Entry) (ledger : List (Interaction F)) : Prop where
  /-- All physical entries, including zero-weight sites, fit the released field. -/
  fits : (Balance.logUp (F := F)).fits ledger.length = true
  /-- The total signed multiplicity of every payload vanishes. -/
  signed : LogUpBalanced ledger
  /-- Active physical occurrences match in the opposite direction. -/
  matched : BalancedInteractions ledger
  /-- Scheduled protocols occupy exactly their independently derived row count. -/
  count : ∀ n, k.sites (ctx := ctx) run rows data entries = some n → ledger.length = n

variable (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List Entry} {suffix : List (Table F)}

private abbrev last (ctx : InstalledAssembly.Context) := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints

attribute [local irreducible] build withPublicChecks WriteMixedSourceTables.ofExecution EnsembleWitness.interactionsWith

private theorem original_receipts (registered : suffix.map Table.component = tables ctx.source ctx.target)
    (bank : WriteMixedControlTables.Remaining ctx.image ctx.source ctx.target (last ctx))
    (checked : ObservationInstallation (ctx := ctx) run routed data hint (last ctx) ctx.header packets entries suffix registered bank) :
    let w := WriteGeneratedByteClients.supervisor run routed (last ctx) data hint ctx.header packets bank
    let old := withPublicChecks (build w suffix registered)
    ∀ k : RetainedProtocol, k.Funded (ctx := ctx) run.1 rows data entries (old.interactionsWith k.channel) := by
  intro w old k
  obtain ⟨_,_,_,_,controls,banks,nodes,words,transfer,permission,_,allocation,tickets,slice,snapshot,record,queue,effects⟩ := checked
  have counted (p : RetainedProtocol) {n : Nat} (scheduled : p.sites (ctx := ctx) run.1 rows data entries = some n)
      (paid : CheckedLedger (old.interactionsWith p.channel) n) :
      p.Funded (ctx := ctx) run.1 rows data entries (old.interactionsWith p.channel) :=
    ⟨paid.fits,paid.signed,paid.matched,fun _ same => paid.size.trans (Option.some.inj (scheduled.symm.trans same))⟩
  have allocated (p : RetainedProtocol) (unscheduled : p.sites (ctx := ctx) run.1 rows data entries = none)
      (member : p.channel ∈ fundedProtocols) : p.Funded (ctx := ctx) run.1 rows data entries (old.interactionsWith p.channel) := by
    obtain ⟨signed,fit,matched⟩ := allocation p.channel member
    exact ⟨fit,signed,matched,fun _ same => by rw [unscheduled] at same; contradiction⟩
  cases k with
  | commit d => exact counted (.commit d) rfl (banks d)
  | hintNode => exact counted .hintNode rfl nodes
  | hintWord => exact counted .hintWord rfl words
  | hintState => exact counted .hintState rfl (queue rfl)
  | hintTransfer => exact counted .hintTransfer rfl transfer
  | permission => exact counted .permission rfl permission
  | hostExit => exact counted .hostExit rfl controls.terminal
  | queueTicket => exact counted .queueTicket rfl tickets
  | slice => exact counted .slice rfl slice
  | hintSnapshot => exact counted .hintSnapshot rfl snapshot
  | record => exact counted .record rfl record
  | request =>
    obtain ⟨size,signed,fit,matchAll⟩ := effects 2
    exact counted .request rfl ⟨size,signed,fit,matchAll⟩
  | octets =>
    obtain ⟨size,signed,fit,matchAll⟩ := effects 3
    exact counted .octets rfl ⟨size,signed,fit,matchAll⟩
  | block => exact allocated .block rfl List.mem_cons_self
  | allocationCursor => exact allocated .allocationCursor rfl (List.mem_cons_of_mem _ List.mem_cons_self)
  | contents => exact allocated .contents rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | wordCursor => exact allocated .wordCursor rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))


variable (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime))
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile CumulativeInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- A retained channel keeps its complete original ledger on the actual funded provider
bank, through installation of the spatial and accounting tables and final Byte funding. -/
theorem RetainedLedger.compiler_ledger {ch : RawChannel F} (scope : RetainedLedger ctx ch)
    (seen : ch ∈ (observer ctx).channels) (notDeclaration : ch ≠ (CommitmentDeclaration.channel (p := SP1Prime)).toRaw)
    (notByte : ch ≠ (Channels.byteChannel (p := SP1Prime)).toRaw)
    (block added : List (Table F)) (roles extraRows) :
    let native := release (ctx := ctx) execution bounds
    let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
    let supervisor := WriteGeneratedByteClients.supervisor native routed (last ctx) data hint ctx.header packets bank
    let previous := withPublicChecks (build supervisor suffix prepared.registered)
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx native.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith ch = previous.interactionsWith ch ∧
      ∀ typed, (ByteFunding.replace ctx full typed).interactionsWith ch = previous.interactionsWith ch := by
  intro native bank supervisor previous initial ordered spatial event full
  have registered : ch ∈ (NativeShard.assembly ctx).channels := by
    unfold NativeShard.assembly
    exact List.mem_append_left _ (List.mem_append_left _ seen)
  have source := fundedWitness_observer_ledger (ctx := ctx) execution bounds routed data hint packets prepared ch seen
    notDeclaration
  have later := scope.compiled registered native.1 routed data hint packets initial block added roles extraRows
  have same : full.interactionsWith ch = previous.interactionsWith ch := later.trans source
  refine ⟨same,fun typed => ?_⟩
  exact (ByteFunding.other_ledger ctx full typed ch notByte).trans same

/-- The retained handoffs keep their original ordered occurrences through both accounting
tables and the regenerated spatial Byte bank. The observer is instantiated at the
actual original provider bank constructed from its own suffix and the release header. -/
theorem RetainedProtocol.compiled_ledger (k : RetainedProtocol)
    (block added : List (Table F)) (roles extraRows) :
    let native := release (ctx := ctx) execution bounds
    let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
    let supervisor := WriteGeneratedByteClients.supervisor native routed (last ctx) data hint ctx.header packets bank
    let previous := withPublicChecks (build supervisor suffix prepared.registered)
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx native.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    full.interactionsWith k.channel = previous.interactionsWith k.channel ∧
      ∀ typed, (ByteFunding.replace ctx full typed).interactionsWith k.channel = previous.interactionsWith k.channel :=
  (k.scope ctx).compiler_ledger routed data hint packets execution bounds prepared (List.mem_of_getElem? (k.observer_slot ctx))
    (by apply ne_of_apply_ne RawChannel.name; cases k <;> first | decide | rename_i d; cases d <;> decide) k.not_byte block added roles extraRows

/-- Release funding of every retained immutable HINT, host and allocation handoff on the
spatial shard. The original installation works for arbitrary Byte banks; here it is
applied to the actual bank underlying this same cumulative witness. -/
theorem compiled_observer_funding
    (previous : ∀ bank, ObservationInstallation (ctx := ctx) (release execution bounds) routed data hint (last ctx) ctx.header
      packets entries suffix prepared.registered bank)
    (block added : List (Table F)) (roles extraRows) :
    let native := release (ctx := ctx) execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx native.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full : EnsembleWitness (withCumulativeResources ctx) := CumulativeInstallation.compile _ (dispatchSlot ctx) event ctx.limits.readBytes
    ∀ k : RetainedProtocol, k.Funded (ctx := ctx) native.1 rows data entries (full.interactionsWith k.channel) ∧
      ∀ typed, k.Funded (ctx := ctx) native.1 rows data entries ((ByteFunding.replace ctx full typed).interactionsWith k.channel) := by
  intro native initial ordered spatial event full k
  let bank := originalObserverBank (ctx := ctx) execution bounds routed data hint packets prepared
  have old := original_receipts native routed data hint packets prepared.registered bank (previous bank) k
  have same := RetainedProtocol.compiled_ledger (ctx := ctx) routed data hint packets execution bounds prepared k block added roles extraRows
  refine ⟨?_,fun typed => ?_⟩
  · rw [show full.interactionsWith k.channel = _ from same.1]
    exact old
  · rw [show (ByteFunding.replace ctx full typed).interactionsWith k.channel = _ from same.2 typed]
    exact old

end SP1Clean.Export.NativeShard.SpatialReads
