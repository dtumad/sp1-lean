module

public import SP1Clean.Export.FinalMemoryLedgerRegistry
import SP1Clean.Export.OrderedSnapshotSources
public import SP1Clean.Export.SpatialRetainedLedgers
public import SP1Clean.Export.CheckedLedger
import SP1Clean.Proofs.Completeness.MixedFinalChangeLedger
import SP1Clean.Proofs.Completeness.MixedFinalValueReceipts
import ToClean.Air.TableSlotEvaluation
import SP1Clean.Proofs.Completeness.MixedSnapshotChanges

/-! # Funding all three target Memory ledgers on the event-counted spatial witness

The evaluated full-record receipts cancel at each address and clock. Both generated
checker tables meet the verifier's complete tagged snapshot difference at their actual
row counts, including the unchanged, restored and padded entries.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.FinalMemoryLedgers

open Circuit Air.Flat Semantics Machine Soundness TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteObservationAssembly OrderedMemoryGapProviders
open MixedTargetMemory WitnessGeneration

private def height (ts : List (Terminal SP1Field)) (ram : Bool) := demandHeight (ts.filter (fun r => r.ram == ram)).length

/-- Count the actual two padded receipt tables, or both change tables plus all verifier pulls. -/
noncomputable def sites (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) (mixed : List MixedCompiledRow)
    (packets : List WriteObservations.Packet) (data : ProverData SP1Field) (hint : ProverHint SP1Field) (k : Kind) :=
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
  let ts := terminals ctx.source.sail.memorySnapshot stream keys data hint
  match k with
  | .value ram => height ts ram + height ts ram
  | .changes => (ctx.source.sail.memorySnapshot.changes ctx.target.sail.memorySnapshot).length + (height ts false + height ts true)

private theorem finalLocation (ctx : InstalledAssembly.Context) (ram : Bool) :
    (OrderedGaps.assembly ctx).tables[(Kind.value ram).first]? = some (WriteSourceRegistry.publisher (.finalizer ram)) := by
  rw [OrderedGaps.boundary_layout]
  cases ram <;> rfl

private theorem checkLocation (ctx : InstalledAssembly.Context) (ram : Bool) :
    (OrderedGaps.assembly ctx).tables[(Kind.value ram).second]? =
      some (WriteMixedFixedResources.component ctx.image ctx.source ctx.target (.check ram)) :=
  SnapshotMembership.after_boundary ctx .check ram

variable (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (old : EnsembleWitness (NativeShard.assembly ctx))

private theorem evaluated (k : Kind) :
    let keys := registerRequests (!(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty)
    let ts := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed) keys data hint
    let fit (ram : Bool) := terminal_count_fit ram _ _ _ (MixedMemoryHistory.canonical run routed) data hint
    let checker (ram : Bool) := checkTable ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot ram ts data (fit ram)
    let ledger := match k with
      | .value ram => (finalTable ram ts data (by simpa only [finalInputs,orderedInputs_length] using fit ram)).interactionsWith k.channel ++
          (checker ram).interactionsWith k.channel
      | .changes => k.demand ctx ++ ((checker false).interactionsWith k.channel ++ (checker true).interactionsWith k.channel)
    (OrderedGaps.withSnapshots ctx run routed data hint packets old).interactionsWith k.channel = ledger := by
  intro keys ts fit checker ledger
  let w := OrderedGaps.withSnapshots ctx run routed data hint packets old
  have checked (ram : Bool) :
      ((TableSlot.ofGetElem? (checkLocation ctx ram)).table w).interactionsWith k.channel = (checker ram).interactionsWith k.channel :=
    TableSlot.interactionsWith_generated w (checkLocation ctx ram)
      (SnapshotClients.table ctx run routed data hint keys .check ram)
      (SnapshotClients.table_component ctx run routed data hint keys .check ram)
      (OrderedGaps.snapshot_client_cells ctx run routed data hint packets old .check ram) k.channel
  cases k with
  | value ram =>
    let k := Kind.value ram
    let left := TableSlot.ofGetElem? (finalLocation ctx ram)
    let right := TableSlot.ofGetElem? (checkLocation ctx ram)
    let t := finalTable ram ts data (by simpa only [finalInputs,orderedInputs_length] using fit ram)
    let published := AccessInventory.publish (.finalizer ram) t rfl
    have cells : (w.tables.map Table.table)[k.first]? = some published.table := by
      unfold w OrderedGaps.withSnapshots
      rw [OrderedGaps.install_arrays]
      cases ram <;> rfl
    have kept : published.interactionsWith k.channel = t.interactionsWith k.channel := by
      apply Table.interactionsWith_eq_of_rows published t k.channel rfl
      apply final_original_interactions
      exact ne_of_apply_ne RawChannel.name (by cases ram <;> decide)
    have pair := TableSlot.pair_ledger left right
      (by change k.first < k.second; cases ram <;> decide) w k.channel (verifier ctx k _)
      (fun i nc nb => outside ctx k nc nb (List.getElem?_eq_getElem i.isLt))
    exact pair.trans (congrArg₂ (· ++ ·) ((TableSlot.interactionsWith_generated w (finalLocation ctx ram) published rfl cells k.channel).trans kept) (checked ram))
  | changes =>
    let k := Kind.changes
    let left := TableSlot.ofGetElem? (checkLocation ctx false)
    let right := TableSlot.ofGetElem? (checkLocation ctx true)
    have pair := TableSlot.pair_ledger_with_verifier left right (by change 94 < 95; decide) w k.channel
      (fun i nc nb => outside ctx k nc nb (List.getElem?_eq_getElem i.isLt))
    exact pair.trans (congrArg₂ (· ++ ·) (verifier ctx k _) (congrArg₂ (· ++ ·) (checked false) (checked true)))

private theorem ordered (k : Kind) :
    CheckedLedger ((OrderedGaps.withSnapshots ctx run routed data hint packets old).interactionsWith k.channel)
      (sites ctx events mixed packets data hint k) := by
  let needed := !(WriteBuffer.packetRows (p := SP1Prime) events packets).isEmpty
  let keys := registerRequests needed
  let s := ctx.source.sail.memorySnapshot
  let t := ctx.target.sail.memorySnapshot
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let ts := terminals s stream keys data hint
  let fit (ram : Bool) := terminal_count_fit ram s stream keys (MixedMemoryHistory.canonical run routed) data hint
  have heights := terminal_native_heights run routed needed data hint
  change height ts false ≤ 2^5 ∧ height ts true ≤ 2^29 at heights
  rw [evaluated ctx run routed data hint packets old k]
  cases k with
  | value ram =>
    have small : height ts ram + height ts ram < SP1Prime := by
      cases ram <;> exact (by omega : _ ≤ 2 * 2 ^ 29).trans_lt (by decide)
    have funded := final_values s t ram ts data (fit ram)
    exact CheckedLedger.of_size_lt funded.1 small funded.2
  | changes =>
    have valid := terminals_valid s stream keys (MixedMemoryHistory.addresses_in_layout run routed) data hint
    have complete := selected_changes run routed keys data hint
    have size : (s.changes t).length ≤ ts.length := by
      rw [← complete.length_eq]
      simpa only [List.length_map] using List.length_filter_le (fun loc => decide (loc ∈ s.changes t)) (ts.map (fun r => MemoryMsg.locOf r.record))
    have counts := (terminal_kinds ts).length_eq
    rw [List.length_append] at counts
    have lo (ram : Bool) : (ts.filter (fun r => r.ram == ram)).length ≤ height ts ram := (demandHeight_bounds _).1
    have ceiling : (s.changes t).length ≤ height ts false + height ts true := by
      refine size.trans ?_
      rw [← counts]
      exact Nat.add_le_add (lo false) (lo true)
    have small : (s.changes t).length + (height ts false + height ts true) < SP1Prime :=
      (by omega : _ ≤ 2*(2^5+2^29)).trans_lt (by decide)
    have funded := final_changes s t ts data fit valid complete
    exact CheckedLedger.of_size_lt funded.1 small funded.2

/-- All three registered target protocols are checked on the installed event-counted compiler. -/
theorem compiled (block added : List (Table SP1Field)) (roles : block.map Table.component = packetComponents)
    (extraRows : added.map Table.component = extra ctx) (k : Kind) :
    let w := OrderedGaps.withSnapshots ctx run routed data hint packets old
    let spatial := install ctx w block added roles extraRows
    let event := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    CheckedLedger (event.interactionsWith k.channel) (sites ctx events mixed packets data hint k) := by
  intro w spatial event
  have absent {c : Component SP1Field} (off : (c.circuit.channels.map RawChannel.name).contains k.channel.name = false) :
      k.channel ∉ c.circuit.channels := fun h => Bool.false_ne_true (off.symm.trans (List.contains_iff_mem.mpr (List.mem_map_of_mem h)))
  have packet (c : Component SP1Field) (used : c ∈ packetComponents) : k.channel ∉ c.circuit.channels := by
    simp only [packetComponents,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> apply absent <;> rcases k with ⟨_|_⟩ | _ <;> rfl
  have extraOff (c : Component SP1Field) (used : c ∈ extra ctx) : k.channel ∉ c.circuit.channels := by
    simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> apply absent
    all_goals change ((QuietOpening.source (p := SP1Prime) ctx.source.sail.memory).name :: _).contains _ = false
    all_goals rw [QuietOpening.source,ByteMemory.wordTable]; rcases k with ⟨_|_⟩ | _ <;> rfl
  rw [event_prior ctx w block added roles extraRows k.channel (registered ctx k) packet extraOff]
  exact ordered ctx run routed data hint packets old k

end SP1Clean.Export.NativeShard.SpatialReads.FinalMemoryLedgers
