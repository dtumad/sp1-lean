import SP1Clean.Export.SnapshotMembershipRegistry
import SP1Clean.Export.SpatialRetainedLedgers
import SP1Clean.Export.OrderedSnapshotSources

/-! # Snapshot membership on the event-counted spatial compiler

The two incoming initializers read their source snapshot. The two outgoing checkers
read their target snapshot. Each bank counts the actual pulls of that same witness.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership

open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteObservationAssembly OrderedMemoryGapProviders
private abbrev F := ZMod SP1Prime

private def readerComponent (ctx : InstalledAssembly.Context) (closing ram : Bool) : Component F :=
  if closing then MixedTargetMemory.checkComponent ctx.target.sail.memorySnapshot ram
  else OrderedMemoryGapProviders.component ctx.source.sail.memorySnapshot (if ram then .ram else .registers)

private theorem readerLocation (ctx : InstalledAssembly.Context) (closing ram : Bool) :
    (OrderedGaps.assembly ctx).tables[clientIndex closing ram]? = some (readerComponent ctx closing ram) := by
  cases closing
  · exact source_at ctx ram
  · exact after_boundary ctx .check ram

private theorem rows {ens : Ensemble F SP1PublicIO} (w : EnsembleWitness ens) {i : Nat} {c : Component F}
    (placed : ens.tables[i]? = some c) (t : Table F) (same : t.component = c)
    (actual : (w.tables.map Table.table)[i]? = some t.table) (ch : RawChannel F) :
    ((TableSlot.ofGetElem? placed).table w).interactionsWith ch = t.interactionsWith ch := by
  let slot := TableSlot.ofGetElem? placed
  have inside : i < w.tables.length := w.same_length ▸ slot.index.isLt
  rw [List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at actual
  apply Table.interactionsWith_eq_of_rows (slot.table w) t ch (Option.some.inj actual)
  exact congrArg (fun c : Component F => c.operations.interactionsWith ch) ((slot.table_component w).trans same.symm)

variable (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (old : EnsembleWitness (NativeShard.assembly ctx))

private theorem physical (closing ram : Bool) :
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    let ch := channel ctx closing ram
    let ordered := OrderedGaps.withSnapshots ctx run routed data hint packets old
    ordered.interactionsWith ch =
      (WriteMixedFixedResources.client run routed data hint keys closing ram).interactionsWith ch ++
      (WriteMixedFixedResources.provider run routed data hint keys closing ram).interactionsWith ch := by
  intro keys ch ordered
  let left := TableSlot.ofGetElem? (readerLocation ctx closing ram)
  let right := TableSlot.ofGetElem? (after_boundary ctx (bankRole closing) ram)
  have pair := TableSlot.pair_ledger left right
    (by change clientIndex closing ram < bankIndex closing ram; cases closing <;> cases ram <;> decide)
    ordered ch (verifier ctx closing ram _) (fun i nc nb => outside ctx closing ram nc nb (List.getElem?_eq_getElem i.isLt))
  rw [pair]
  apply congrArg₂ (· ++ ·)
  · cases closing
    · let s := ctx.source.sail.memorySnapshot
      let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
      let ts := terminals s stream keys data hint
      let opens := QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells stream) (ts.map Terminal.key).toArray
        (WriteBuffer.packetRows (p := SP1Prime) events packets)
      let fit (r : Bool) := terminal_count_fit r s stream keys (MixedMemoryHistory.canonical run routed) data hint
      let t := fundedInitial s ram ts data (fit ram) (openingEdges opens)
      have cells : (ordered.tables.map Table.table)[clientIndex false ram]? = some t.table := by
        unfold ordered OrderedGaps.withSnapshots
        rw [OrderedGaps.install_arrays]
        cases ram <;> rfl
      have keep := rows ordered (readerLocation ctx false ram) t (by cases ram <;> rfl) cells ch
      apply keep.trans
      apply fundedTable_preserves
      apply ne_of_apply_ne RawChannel.name
      change (channel ctx false ram).name ≠ _
      rw [channel_name]
      cases ram <;> decide
    · exact rows ordered (readerLocation ctx true ram) (SnapshotClients.table ctx run routed data hint keys .check ram)
        (by cases ram <;> rfl) (OrderedGaps.snapshot_client_cells ctx run routed data hint packets old .check ram) ch
  · have generated := rows ordered (after_boundary ctx (bankRole closing) ram)
      (SnapshotClients.table ctx run routed data hint keys (bankRole closing) ram)
      (SnapshotClients.table_component ctx run routed data hint keys (bankRole closing) ram)
      (OrderedGaps.snapshot_client_cells ctx run routed data hint packets old (bankRole closing) ram) ch
    refine generated.trans ?_
    cases closing <;> rfl

private theorem empty {cs : List (Component F)} {ts : List (Table F)} {ch : RawChannel F}
    (same : ts.map Table.component = cs) (absent : ∀ c ∈ cs, ch ∉ c.circuit.channels) :
    ts.flatMap (·.interactionsWith ch) = [] :=
  List.flatMap_eq_nil_iff.mpr fun t used => t.interactionsWith_nil_of_channel_not_mem
    (absent _ (same ▸ List.mem_map_of_mem used))

/-- The compiled witness pays one of the four endpoint membership protocols at its exact size. -/
theorem compiled {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData F) (hint : ProverHint F) (packets : List WriteObservations.Packet)
    (old : EnsembleWitness (NativeShard.assembly ctx)) (block added : List (Table F))
    (roles : block.map Table.component = packetComponents) (extraRows : added.map Table.component = extra ctx)
    (closing ram : Bool) :
    let native := run.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native)
    let ordered := OrderedGaps.withSnapshots ctx native routed data hint packets old
    let spatial := install ctx ordered block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    CheckedLedger (event.interactionsWith (channel ctx closing ram)) (sites ctx closing ram events mixed packets data hint) := by
  intro native ordered spatial event
  let ch := channel ctx closing ram
  have reg : ch ∈ (assembly ctx).channels := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (registered ctx closing ram))
  have oldLedger := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events ch reg
  have absent {c : Component F} (off : (c.circuit.channels.map RawChannel.name).contains (name closing ram) = false) :
      ch ∉ c.circuit.channels := by
    intro used
    have named := List.mem_map_of_mem (f := RawChannel.name) used
    change (channel ctx closing ram).name ∈ _ at named
    rw [channel_name] at named
    exact Bool.false_ne_true (off.symm.trans (List.contains_iff_mem.mpr named))
  have packetOff (c : Component F) (used : c ∈ packetComponents) : ch ∉ c.circuit.channels := by
    simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> apply absent <;> cases closing <;> cases ram <;> rfl
  have addedOff (c : Component F) (used : c ∈ extra ctx) : ch ∉ c.circuit.channels := by
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> apply absent
    all_goals change ((QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _).contains _ = false
    all_goals rw [QuietOpening.source,ByteMemory.wordTable]; cases closing <;> cases ram <;> rfl
  have retained := retain_ledger ctx ordered block added roles extraRows ch
    ((empty (original_packet_window ctx ordered) packetOff).trans (empty roles packetOff).symm)
  rw [empty extraRows addedOff,List.append_nil] at retained
  rw [show event.interactionsWith (channel ctx closing ram) = ordered.interactionsWith ch from oldLedger.trans retained,
    physical ctx native routed data hint packets old closing ram]
  exact generated run preset routed data hint packets closing ram

end SP1Clean.Export.NativeShard.SpatialReads.SnapshotMembership
