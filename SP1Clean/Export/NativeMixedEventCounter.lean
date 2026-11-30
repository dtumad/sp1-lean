import SP1Clean.Export.NativeProgramCounter
import SP1Clean.Export.NativeShardCompilation
import SP1Clean.Proofs.Completeness.MixedProgramFetches

/-! # Counting the canonical mixed compiler's actual events on the public shard

The original fixed-resource compiler supplies ROM cells at slot six. The observer and
declaration builders preserve those cells, so reading the physical multiplicity column
on the funded public witness counts the routed execution. This funds the 119th table at
the actual advertised ceiling using only the semantic execution.
-/

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard Channels
  WriteObservationAssembly WriteSourceRegistry
private abbrev F := ZMod SP1Prime
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (bounds : ctx.limits.LE (.native SP1Prime))
  {rows : List MixedCompiledRow}
  (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
  (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
  {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
  (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private theorem append_at {α : Type*} {i : ℕ} {xs : List α} {a : α} (member : xs[i]? = some a) (tail : List α) :
    (xs ++ tail)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp member).1]
  exact member

private theorem build_at {image : ProgramImage} {source target : ExecutionSnapshot} {last : HostHintQueue.State F}
    (original : EnsembleWitness (base image source target last)) (suffix : List (Table F))
    (registered : suffix.map Table.component = tables source target) {i : ℕ} {cells : List (Array F)}
    (found : (original.tables.map Table.table)[i]? = some cells) :
    ((build original suffix registered).tables.map Table.table)[i]? = some cells := by
  unfold build
  rw [Ensemble.AppendedTables.extend_arrays]
  apply append_at
  rw [installSources,Ensemble.SameRows.arrays]
  exact found

private theorem declarations_at (obs : EnsembleWitness (observer ctx)) {i : ℕ} {cells : List (Array F)}
    (found : (obs.tables.map Table.table)[i]? = some cells) :
    ((statementWitness (ctx := ctx) execution obs data).tables.map Table.table)[i]? = some cells := by
  change ((withFundedDeclarations (ctx := ctx) execution obs data).tables.map Table.table)[i]? = _
  unfold withFundedDeclarations appendDeclaration
  rw [Ensemble.AppendedTables.extend_arrays]
  exact append_at found _

attribute [local irreducible] WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing
  WriteObservationAssembly.withCursors WriteObservationAssembly.assembly HostLocalCore.tables LocalCore.tables
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views

private theorem cells_of_at {P : TypeMap} [ProvableType P] {e : Ensemble F P} {c : Component F}
    (slot : TableSlot e.tables c) (w : EnsembleWitness e) {cells : List (Array F)}
    (found : (w.tables.map Table.table)[slot.index.val]? = some cells) : (slot.table w).table = cells := by
  have inside : slot.index.val < w.tables.length := w.same_length ▸ slot.index.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some] at found
  exact Option.some.inj found

private theorem original_at (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (last : HostHintQueue.State F) (input : List (Interaction F)) (typed : WriteByteConsumers.Reads input) :
    ((supervisorFromReads run routed last data hint ctx.header packets input typed).tables.map Table.table)[6]? =
      some (MixedProgramFetches.table run.1 routed data).table := by
  let bank := WriteByteProviderInstallation.ofReaders ctx.image ctx.source ctx.target last data input (fun i m => (typed i m).2)
  let controls := WriteMixedControlTables.install run routed data bank
  exact WriteMixedFixedResources.original_arrays run routed data hint packets ctx.header controls .program

/-- The populated ROM column of the final public witness counts its real mixed event tape. -/
theorem fundedWitness_event_weight :
    (ProgramCounterInstallation.weights _ _ (programSlot ctx)
      (fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared)).sum = (events.length : F) := by
  let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
    ⟨execution.1.1.mono bounds,execution.1.2⟩
  let last := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let input := WriteGeneratedByteClients.demand run routed last data hint ctx.header packets suffix
  have limbs := ((releaseStatementExecution_iff ctx.commitments).mp execution).1.headerSpecs.1
  let typed := WriteGeneratedByteClients.reads run routed last data hint ctx.header packets limbs suffix prepared.byteReads
  let original := supervisorFromReads run routed last data hint ctx.header packets input typed
  let full := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
  let rom := MixedProgramFetches.table run.1 routed data
  have source : (original.tables.map Table.table)[6]? = some rom.table :=
    original_at routed data hint packets run last input typed
  have built := build_at original suffix prepared.registered source
  have atSlot : (full.tables.map Table.table)[6]? = some rom.table :=
    declarations_at execution data (withPublicChecks (build original suffix prepared.registered)) built
  have cells := cells_of_at (programSlot ctx) full atSlot
  have ledger := Table.interactionsWith_eq_of_rows ((programSlot ctx).table full) rom programChannel.toRaw cells (by
    rw [(programSlot ctx).table_component full]; rfl)
  rw [ProgramCounterInstallation.weights_eq]
  change (((programSlot ctx).table full).interactionsWith programChannel.toRaw |>.map Interaction.signedMult).sum = _
  rw [ledger]
  exact MixedProgramFetches.event_weight run.1 routed data

/-- The public limit follows from the actual execution, even when it exceeds the field. -/
theorem fundedWitness_events :
    (ProgramCounterInstallation.weights _ _ (programSlot ctx)
      (fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared)).sum.val ≤ ctx.limits.events := by
  rw [fundedWitness_event_weight, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans execution.1.1.work.1

/-- Once the original canonical physical ledgers are funded and fit, adjoining the event
counter needs no additional premise and preserves the exact original height vector. -/
theorem fundedWitness_event_statement
    (fit : (fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).InteractionsFit .logUp)
    (raw : (fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).Balanced .logUp) :
    (withEventCounter ctx).Statement .logUp ctx.header
      ((fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared).heights ++ [1]) := by
  obtain ⟨same,valid⟩ := fundedWitness_rows (ctx := ctx) execution bounds routed data hint packets prepared
  rw [← same]
  exact withEventCounter_compile ctx _ valid fit raw (fundedWitness_events execution bounds routed data hint packets prepared)

private theorem from_observer {ch : RawChannel F} (registered : ch ∈ (observer ctx).channels) : ch ∈ (assembly ctx).channels :=
  List.mem_append_left _ (List.mem_append_left _ registered)

private theorem byte_in_assembly : (byteChannel (p := SP1Prime)).toRaw ∈ (assembly ctx).channels := by
  let last := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let seen := preprocessing ctx.image ctx.source ctx.target last
  let span : TableSlot seen.tables WriteBuffer.spanComponent := slot ctx.image ctx.source ctx.target last 3
  have reg := seen.tables_channels _ (span.component_eq ▸ List.getElem_mem span.index.isLt)
    (show byteChannel.toRaw ∈ WriteBuffer.spanComponent.circuit.channels from List.mem_cons_self)
  apply from_observer
  unfold observer native WriteObservationAssembly.assembly withCursors
  exact List.mem_append_left _ reg

/-- The canonical mixed compiler produces 119 constrained physical tables, the complete
funded Byte ledger, checked commitment-declaration occurrences and a funded event count
from the release execution alone throughout the fixed-provider preset. -/
theorem compiled_event_rows
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    ∃ w : EnsembleWitness (withEventCounter ctx), w.publicInput = ctx.header ∧ w.Constraints ∧
      LogUpBalanced (w.interactionsWith byteChannel.toRaw) ∧
      CheckedLedger (w.interactionsWith CommitmentDeclaration.channel.toRaw) (CommitmentReaders.sites execution.1.1) ∧
      LogUpBalanced (w.interactionsWith (WeightedCounter.channel F (ProgramCounterInstallation.name (assembly ctx)))) := by
  let data := ProverData.empty F
  let hint := ProverHint.empty F
  obtain ⟨rows, routed, packets, _, front, _, entries, _, _, _, _, alloc, _, _, cap, _, plan, _, _, _, _, _, _, _,
    prepared, _⟩ :=
    native_observation_allocation (ctx := ctx) execution preset data hint
  let allowed := preset.trans InstalledAssembly.fixedProviderPreset_le_native
  let old := fundedWitness (ctx := ctx) execution allowed routed data hint packets prepared
  let compile := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) old ctx.limits.events
  obtain ⟨header,checked⟩ := fundedWitness_rows (ctx := ctx) execution allowed routed data hint packets prepared
  have within := fundedWitness_events execution allowed routed data hint packets prepared
  let prior := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) old ctx.limits.events
  refine ⟨compile,header,ProgramCounterInstallation.compile_constraints _ _ _ old _ (endpoint_lookup_free ctx) checked within,?_,?_,
    ProgramCounterInstallation.compile_counter_balance _ _ _ old _⟩
  · exact Eq.mpr (congrArg LogUpBalanced (prior _ (byte_in_assembly (ctx := ctx))))
      (fundedWitness_byte (ctx := ctx) execution allowed routed data hint packets prepared).1
  · exact Eq.mpr (congrArg (fun xs => CheckedLedger xs (CommitmentReaders.sites execution.1.1))
      (prior _ (from_observer (declarations_registered ctx))))
      (fundedWitness_declarations (ctx := ctx) execution allowed routed data hint packets prepared)

end SP1Clean.Export.NativeShard
