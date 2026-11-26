import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Proofs.Completeness.HintHandlerTransfers

/-! # HINT_READ funding on the generated spatial resource witness

The original call handler, continuing transfers and final transfers keep their genuine padded
arrays through both counter installations. Their combined Byte demand is paid by the same
execution's HINT_READ bytes and number of calls.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteSourceRegistry WriteObservationAssembly
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}

/-- Exact original HINT_READ row arrays at the three physical indices, including all padding. -/
structure HintReadRows (cells : List (List (Array F)))
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events) (data : ProverData F) : Prop where
  handler : cells[63]? = some (HintHandlers.readTable run data).table
  transfer : ∀ last, cells[(publisherIndex (.host (.word last))).val]? = some (HintHandlers.transferTable run last data).table

variable (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (bounds : ctx.limits.LE (.native SP1Prime))
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    {entries : List WriteEffects.Witness.Entry} {suffix : List (Table F)}
    (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)

private abbrev release : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
  ⟨execution.1.1.mono bounds,execution.1.2⟩

/-- Original generated control rows survive funding, source publication, public checks and declarations. -/
theorem funded_control_cells (k : WriteMixedControlTables.Index) :
    let run := release (ctx := ctx) execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    (initial.tables.map Table.table)[WriteMixedControlTables.position k]? = some (WriteMixedControlTables.table run routed data k).table := by
  intro run initial
  unfold initial fundedWitness
  apply assembled_original_cells
  unfold supervisorFromReads WriteGeneratedByteClients.supervisor
  apply WriteMixedControlTables.original_arrays

/-- Commitment lanes and ordinary observation retain their generated arrays through the original funding pass. -/
theorem funded_host_cells (k : WriteMixedHostTables.Index) :
    let run := release (ctx := ctx) execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    (initial.tables.map Table.table)[WriteMixedHostTables.position k]? = some (WriteMixedHostTables.table run.1 data k).table := by
  intro run initial
  unfold initial fundedWitness
  apply assembled_original_cells
  unfold supervisorFromReads WriteGeneratedByteClients.supervisor
  apply WriteMixedHostTables.original_arrays

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- The same event-counted base used by the packet compiler contains the actual handler and
the two original transfer arrays generated from its native execution. -/
theorem compiled_hint_read_rows (block added : List (Table F)) (roles extra) :
    let run := release (ctx := ctx) execution bounds
    let initial := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let ordered := OrderedGaps.withSnapshots ctx run.1 routed data hint packets initial
    let spatial := install ctx ordered block added roles extra
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    HintReadRows (ctx := ctx) (events := events) (full.tables.map Table.table) run.1 data := by
  intro run initial ordered spatial full
  have retained (i : Fin 98) (later : 6 ≤ i.val) (other : SnapshotClients.roleAt i.val = none) :
      (full.tables.map Table.table)[i.val]? = (initial.tables.map Table.table)[i.val]? :=
    (event_original_cells ctx ordered block added roles extra i).trans
      (OrderedGaps.retained_arrays ctx run.1 routed data hint packets initial i.val later other)
  constructor
  · exact (retained 63 (by decide) (by decide)).trans
      (funded_control_cells (ctx := ctx) execution bounds routed data hint packets prepared .hintRead)
  · intro last
    let id := WriteProbe.AccessInventory.Source.host (.word last)
    have same := funded_source_arrays (ctx := ctx) execution bounds routed data hint packets prepared id
    exact (retained (publisherIndex (.host (.word last))) (by cases last <;> decide) (by cases last <;> decide)).trans same

/-- Appending cumulative resources retains all three exact arrays on the final witness. -/
theorem HintReadRows.cumulative {w : EnsembleWitness (withEventCounter ctx)} {run data}
    (h : HintReadRows (ctx := ctx) (events := events) (w.tables.map Table.table) run data) :
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) w ctx.limits.readBytes
    HintReadRows (ctx := ctx) (events := events) (full.tables.map Table.table) run data :=
  ⟨(cumulative_original_cells ctx w 63).trans h.handler,fun last => (cumulative_original_cells ctx w (publisherIndex (.host (.word last)))).trans (h.transfer last)⟩

/-- Physical HINT_READ heights are the three separately rounded semantic demands. This
accessor applies before and after the cumulative installation. -/
theorem HintReadRows.heights {ens : Ensemble F SP1PublicIO} {w : EnsembleWitness ens} {run data}
    (h : HintReadRows (ctx := ctx) (events := events) (w.tables.map Table.table) run data) :
    let lengths := events.filterMap HintReadDemand.length?
    w.heights[63]? = some (WitnessGeneration.demandHeight lengths.length) ∧ ∀ last,
      w.heights[(publisherIndex (.host (.word last))).val]? = some (WitnessGeneration.demandHeight
        (if last then lengths.length else HintReadDemand.continuing lengths)) := by
  intro lengths
  have height {i : ℕ} {t : Table F} (found : (w.tables.map Table.table)[i]? = some t.table) :
      w.heights[i]? = some t.length := by
    have size := congrArg (Option.map List.length) found
    simpa only [EnsembleWitness.heights,List.getElem?_map,Option.map_map,Option.map_some,Function.comp_def,Table.length] using size
  obtain ⟨head,_,_,words⟩ := HintHandlers.tables_heights run data
  rw [HintHandlers.readRows_length run] at head
  refine ⟨(height h.handler).trans (congrArg some head),?_⟩
  intro last
  exact (height (h.transfer last)).trans (congrArg some ((words last).1.trans
    (congrArg WitnessGeneration.demandHeight (HintReadTransfers.selected_length run last))))

/-- The three genuine physical tables in call, continuing-transfer and final-transfer order. -/
def hintReadTables (w : EnsembleWitness (withCumulativeResources ctx)) : List (Table F) :=
  [originalTable ctx w 63,originalTable ctx w 84,originalTable ctx w 85]

/-- Every retained channel has the literal ledger of the three generated HINT_READ tables. -/
theorem HintReadRows.ledger {w : EnsembleWitness (withCumulativeResources ctx)} {run data}
    (h : HintReadRows (ctx := ctx) (events := events) (w.tables.map Table.table) run data)
    (ch : RawChannel F) (keep : ch ≠ WriteProbe.readbackChannel.toRaw) :
    ((hintReadTables w).flatMap (·.interactionsWith ch)) =
      ([HintHandlers.readTable run data,HintHandlers.transferTable run false data,HintHandlers.transferTable run true data].flatMap
        (·.interactionsWith ch)) := by
  let finish := HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  have handler := original_table_ledger ctx w 63 (by decide) (by decide) (HintHandlers.readTable run data)
    (WriteMixedControlTables.registered_at ctx.image ctx.source ctx.target finish .hintRead) h.handler ch keep
  have word (last : Bool) : (originalTable ctx w (publisherIndex (.host (.word last)))).interactionsWith ch = (HintHandlers.transferTable run last data).interactionsWith ch := by
    apply original_table_ledger ctx w (publisherIndex (.host (.word last))) (by cases last <;> decide) (by cases last <;> decide) _ _ (h.transfer last) ch keep
    exact WriteSourceRegistry.original_at ctx.image ctx.source ctx.target finish (.host (.word last))
  simp only [hintReadTables,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg₂ List.append handler (congrArg₂ List.append (word false) (word true))

/-- Actual bytes and calls pay the three physical padded ledgers jointly. The numeric reservation
also uses the native tick bound for HINT_READ headers. -/
theorem HintReadRows.byte_reservation {w : EnsembleWitness (withCumulativeResources ctx)}
    (execution : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {data}
    (h : HintReadRows (ctx := ctx) (events := events) (w.tables.map Table.table)
      (execution.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)) data) :
    let n := ((hintReadTables w).flatMap (·.interactionsWith byte)).length
    n ≤ 3 * ctx.limits.writeBytes + 24 * (events.filterMap HintReadDemand.length?).length ∧ n ≤ 51904512 := by
  let run := execution.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)
  obtain ⟨header,small,_,words⟩ := HintHandlers.tables_heights run data
  rw [HintHandlers.readRows_length run] at header
  have cont := (words false).1.trans (congrArg WitnessGeneration.demandHeight (HintReadTransfers.selected_length run false))
  have last := (words true).1.trans (congrArg WitnessGeneration.demandHeight (HintReadTransfers.selected_length run true))
  have bound := HintReadCapacity.padded_counts_le execution (HintHandlers.readTable run data)
    (HintHandlers.transferTable run false data) (HintHandlers.transferTable run true data) rfl rfl rfl header cont (last.trans header.symm)
  have calls := (WitnessGeneration.demandHeight_bounds (events.filterMap HintReadDemand.length?).length).1.trans (header.symm.le.trans small)
  have paid : ctx.limits.writeBytes ≤ 2^24 := preset.2.2.2.1
  dsimp only
  rw [h.ledger byte (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") eq))]
  exact ⟨bound.2.2.2.1,bound.2.2.2.1.trans (by omega)⟩

end SP1Clean.Export.NativeShard.SpatialReads
