module

public import SP1Clean.Export.SpatialByteCapacity
public import SP1Clean.Export.SpatialReadBlock
public import SP1Clean.Export.NativeShardCompilation
public import SP1Clean.Export.OrderedSnapshotCompilation
import SP1Clean.Proofs.Completeness.OrderedMemoryRamCount

/-! # Physical RAM and aligned-word heights through spatial compilation

The counted ROM and two cumulative-resource tables retain the five Byte-client
heights from the original RAM history and the chronological WRITE packets.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteObservationAssembly WriteSourceRegistry WriteEffects.Witness

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (data : ProverData SP1Field)

attribute [local irreducible] NativeShard.assembly withDeclarations withFundedDeclarations
  WriteSourceRegistry.base WriteObservationAssembly.build WriteObservationAssembly.preprocessing

private theorem declaration_heights (w : EnsembleWitness (observer ctx)) :
    (statementWitness (ctx := ctx) execution w data).heights = (withFundedDeclarations (ctx := ctx) execution w data).heights := rfl

private theorem declaration_prefix (w : EnsembleWitness (observer ctx)) (inside : 104 < w.heights.length) :
    (withFundedDeclarations (ctx := ctx) execution w data).heights[104]? = w.heights[104]? := by
  unfold withFundedDeclarations appendDeclaration
  rw [Ensemble.AppendedTables.extend_heights,List.getElem?_append_left inside]

private theorem decoder_from_build
    (original : EnsembleWitness (base ctx.image ctx.source ctx.target ctx.rebasedHintQueue))
    (suffix : List (Table SP1Field)) (registered : suffix.map Table.component = tables ctx.source ctx.target) :
    (statementWitness (ctx := ctx) execution (withPublicChecks (build original suffix registered)) data).heights[104]? =
      (suffix.map Table.length)[6]? := by
  let pre := build original suffix registered
  have n : original.heights.length = 98 := (List.length_map ..).trans (original.same_length.symm.trans (base_length ..))
  have m : suffix.length = 19 := (List.length_map ..).symm.trans (congrArg List.length registered)
  have size : pre.heights.length = 117 := by rw [show pre.heights = _ from build_heights ..,List.length_append,List.length_map,n,m]
  rw [declaration_heights (ctx := ctx) execution data (withPublicChecks pre)]
  change (withFundedDeclarations (ctx := ctx) execution (withPublicChecks pre) data).heights[104]? = _
  refine (declaration_prefix (ctx := ctx) execution data (withPublicChecks pre) (by change 104 < pre.heights.length; omega)).trans ?_
  change pre.heights[104]? = _
  rw [show pre.heights = _ from build_heights ..,List.getElem?_append_right (by omega),n]

/-- The chronological observer places its real aligned-word octet decoder at suffix slot six. -/
theorem observation_decoder_height {source target : ExecutionSnapshot} {entries : List Entry}
    (front : List (Table SP1Field)) (registered : front.map Table.component = (tables source target).take 5)
    (s : SixTables entries source.host target.host) (cap : EffectFits events entries (.fromEndpoints source.host target.host))
    (realized : cap.Realized data) (metadata : Table SP1Field) (hints plans : List (Table SP1Field)) :
    ((front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans).map Table.length)[6]? =
      some (WitnessGeneration.demandHeight (WriteObservations.wordProbes (inputs entries).packets)) := by
  have size : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
  rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,size]; decide),List.length_map,size]
  exact congrArg some realized.2.1.2.2.2

private theorem snapshot_decoder_height (w : EnsembleWitness (NativeShard.assembly ctx))
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet) :
    (OrderedGaps.withSnapshots ctx run routed data hint packets w).heights[104]? = w.heights[104]? := by
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  let base := SnapshotClients.install ctx run routed data hint keys w
  have rows := SnapshotClients.install_other_arrays ctx run routed data hint keys w 104 (by decide)
  have height := congrArg (Option.map List.length) rows
  simp only [List.getElem?_map,Option.map_map] at height
  unfold OrderedGaps.withSnapshots
  rw [OrderedGaps.install_heights,List.getElem?_append_right (by change 6 ≤ 104; decide),List.getElem?_drop]
  change base.heights[104]? = w.heights[104]?
  simpa only [base,EnsembleWitness.heights,List.getElem?_map,Table.length,Function.comp_def] using height

private theorem installed_heights (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block) (roles added) :
    (install ctx w b.previous b.added roles added).heights =
      (w.heights.take 98 ++ (b.previous.map Table.length ++ w.heights.drop 103)) ++ b.added.map Table.length := by
  have counts : (install ctx w b.previous b.added roles added).heights =
      ((packetWindow ctx).fill w b.previous ++ b.added).map Table.length := by
    rw [install, EnsembleWitness.ofTables_heights]
  rw [TableWindow.fill, List.map_append, List.map_append, List.map_append, List.map_take, List.map_drop] at counts
  exact counts

private theorem placed_heights (w : EnsembleWitness (OrderedGaps.assembly ctx)) (b : Block) (roles added)
    {ram words : ℕ} (hi : w.heights[1]? = some ram) (hf : w.heights[4]? = some ram) (ht : w.heights[95]? = some ram)
    (hd : w.heights[104]? = some words) (hw : b.words.length = words) :
    let spatial := install ctx w b.previous b.added roles added
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    SharedByteHeights full.heights ram words := by
  intro spatial full
  have size : w.heights.length = 118 := (List.length_map ..).trans (w.same_length.symm.trans (OrderedGaps.table_count ctx))
  let front := w.heights.take 98
  let middle := b.previous.map Table.length
  let back := w.heights.drop 103
  have n : front.length = 98 := by simp [front,size]
  have m : middle.length = 5 := rfl
  have l : back.length = 15 := by simp [back,size]
  have heights : full.heights = front ++ (middle ++ (back ++ (b.added.map Table.length ++ [1]))) := by
    rw [show full.heights = _ from ProgramCounterInstallation.compile_heights ..,
      show spatial.heights = _ from installed_heights w b roles added]
    simp only [List.append_assoc,front,middle,back]
  have early {i : ℕ} (small : i < 98) : full.heights[i]? = w.heights[i]? := by
    rw [heights,List.getElem?_append_left (by omega),show front = _ from rfl,List.getElem?_take_of_lt small]
  refine ⟨(early (by decide)).trans hi,(early (by decide)).trans hf,(early (by decide)).trans ht,?_,?_⟩
  · rw [heights,List.getElem?_append_right (by omega),n,List.getElem?_append_left (by omega)]
    exact congrArg some hw
  · rw [heights,List.getElem?_append_right (by omega),n,List.getElem?_append_right (by omega),m,
      List.getElem?_append_left (by omega),show back = _ from rfl,List.getElem?_drop]
    exact hd

attribute [local irreducible] OrderedGaps.assembly SpatialReads.assembly
  ProgramCounterInstallation.compile install OrderedGaps.withSnapshots fundedWitness

/-- All five physical heights on the same event-counted witness, using the authentic
decoder in the observation suffix and the word table in the replacement packet block. -/
theorem compiled_byte_heights (bounds : ctx.limits.LE (.native SP1Prime)) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    {entries : List Entry} {suffix : List (Table SP1Field)} (prepared : ObserverRows ctx.source ctx.target ctx.limits entries suffix)
    (b : Block) (roles added)
    (wordHeight : b.words.length = WitnessGeneration.demandHeight (WriteObservations.wordProbes packets))
    (decoderHeight : (suffix.map Table.length)[6]? = some b.words.length) :
    let original := fundedWitness (ctx := ctx) execution bounds routed data hint packets prepared
    let native := execution.1.1.mono bounds
    let ordered := OrderedGaps.withSnapshots ctx native routed data hint packets original
    let spatial := install ctx ordered b.previous b.added roles added
    let full := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    SharedByteHeights full.heights
      (WitnessGeneration.demandHeight (QuietWordIntervals.touchedCells (MixedMemoryHistory.stream ctx.image ctx.source events mixed)).card)
      (WitnessGeneration.demandHeight (WriteObservations.wordProbes packets)) := by
  intro original native ordered spatial full
  have ram := OrderedGaps.boundary_heights ctx native routed data hint packets original true
  dsimp only at ram
  rw [ram_count_eq _ _ _ (MixedMemoryHistory.addresses_in_layout native routed) data hint] at ram
  apply placed_heights ordered b roles added ram.1 ram.2.1 ram.2.2 _ wordHeight
  rw [show ordered.heights[104]? = original.heights[104]? from snapshot_decoder_height data original native routed hint packets]
  have h : original.heights[104]? = (suffix.map Table.length)[6]? := by
    unfold original fundedWitness
    apply decoder_from_build
  rw [h,decoderHeight,wordHeight]

end SP1Clean.Export.NativeShard.SpatialReads
