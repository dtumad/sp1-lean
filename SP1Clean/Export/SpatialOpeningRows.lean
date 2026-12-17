module

public import SP1Clean.Export.SpatialReadBlock
public import SP1Clean.Export.OrderedSnapshotCompilation

/-! # Quiet-opening provenance on the spatial block

The selected opening array is constructed from the aligned word intervals of the
genuine packet tape at the cuts in the same original Memory history. These same rows
determine the charged gap sites and the counted rank-pair emissions.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary

variable (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (mixed : List MixedCompiledRow)
    (packets : List WriteObservations.Packet) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

private abbrev batch := WriteBuffer.packetRows (p := SP1Prime) events packets
private noncomputable abbrev stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed

/-- The bounded clipped openings derived from the true word ranges of each WRITE. -/
noncomputable def openingInputs :=
  let rows := terminals ctx.source.sail.memorySnapshot (stream ctx events mixed)
    (registerRequests (!(batch events packets).isEmpty)) data hint
  QuietOpening.inputs ctx.source.sail.memory (QuietWordIntervals.touchedCells (stream ctx events mixed))
    (rows.map Terminal.key).toArray (batch events packets)

/-- One occurrence per padded register final key, RAM final key, terminal, and opening. -/
@[expose] noncomputable def gapSites : ℕ :=
  let rows := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed)
    (registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)) data hint
  gapCost rows (openingInputs ctx events mixed packets data hint).length

/-- The installed opening table has precisely these genuine, generated rows. -/
@[expose] def Block.FromOpenings (b : Block) : Prop :=
  ∃ h, b.opening = QuietOpening.table ctx.source.sail.memory (openingInputs ctx events mixed packets data hint) data h

/-- The physically installed source providers pay the selected opening array, before
reattaching the other packet roles and the independent event counter. -/
theorem source_gap_funded
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (collected : WriteObservations.packets? (policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events = some packets)
    (initial : EnsembleWitness (NativeShard.assembly ctx)) (b : Block) (origin : b.FromOpenings ctx events mixed packets data hint) :
    let w := OrderedGaps.withSnapshots ctx run routed data hint packets initial
    let ch := (OrderedMemoryGap.channel (p := SP1Prime)).toRaw
    CheckedLedger (w.interactionsWith ch ++ b.opening.interactionsWith ch) (gapSites ctx events mixed packets data hint) := by
  intro w ch
  let keys := registerRequests (!(batch events packets).isEmpty)
  let base := SnapshotClients.install ctx run routed data hint keys initial
  obtain ⟨h,_,_,size,paid,fits,matched⟩ := OrderedGaps.compiled ctx base run routed collected data hint
  obtain ⟨_,placed⟩ := origin
  rw [placed]
  exact ⟨size,paid,fits,matched⟩

/-- Only the opening among the replaced or appended rows uses the rank-pair channel.
The event-counted shard therefore has exactly the paid source and opening ledger. -/
theorem whole_gap (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block)
    {original : AccessInventory.Source → Table SP1Field} {reg} (cert : b.Certified ctx original reg) :
    let ch := (OrderedMemoryGap.channel (p := SP1Prime)).toRaw
    let spatial := install ctx w b.previous b.added cert.previous_roles cert.added_roles
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    full.interactionsWith ch = w.interactionsWith ch ++ b.opening.interactionsWith ch := by
  intro ch spatial full
  have native : ch ∉ (NativeShard.assembly ctx).channels := fun used => OrderedGaps.fresh ctx (List.mem_map_of_mem used)
  have silent (ts : List (Table SP1Field)) (roles : ts.map Table.component = packetComponents) : ts.flatMap (·.interactionsWith ch) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t used
    apply t.interactionsWith_nil_of_channel_not_mem
    exact fun member => native ((NativeShard.assembly ctx).tables_channels t.component
      (packet_in_native ctx (roles ▸ List.mem_map_of_mem used)) member)
  let src := QuietOpening.source (p := SP1Prime) ctx.source.sail.memory
  have fixed : b.fixed.component = src.component (WordIntervalReads.index_bound ctx.source.sail.memory _) := by
    exact Option.some.inj (congrArg (fun xs : List (Component SP1Field) => xs[1]?) cert.added_roles)
  have unused : b.fixed.interactionsWith ch = [] := by
    apply b.fixed.interactionsWith_nil_of_channel_not_mem
    rw [fixed]
    change ch ∉ [src.channel.toRaw]
    intro same
    have eq := List.mem_singleton.mp same
    exact word_channel_absent ctx (eq ▸ (show ch ∈ (OrderedGaps.assembly ctx).channels from List.mem_cons_self))
  have prior := ProgramCounterInstallation.prior_ledger (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events ch
    (List.mem_cons_of_mem _ List.mem_cons_self)
  change full.interactionsWith ch = spatial.interactionsWith ch at prior
  rw [prior,retain_ledger _ _ _ _ _ _ _ ((silent _ (original_packet_window ctx w)).trans (silent _ cert.previous_roles).symm)]
  simp only [Block.added,List.flatMap_cons,List.flatMap_nil,unused,List.append_nil]

end SP1Clean.Export.NativeShard.SpatialReads
