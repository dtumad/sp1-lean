import SP1Clean.Export.SpatialReadRegistry
import SP1Clean.Export.OrderedSnapshotSources
import SP1Clean.Export.NativeProgramCounter
import ToClean.Air.TableWindow

/-! # Installing the spatial WRITE block on the native shard

The temporal, probe, packet, span and word arrays replace the five original read
roles. The quiet-opening and aligned-word source arrays are appended to the same
canonical witness. All other physical arrays are retained.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Machine Soundness TraceGen WriteProbe WriteSourceRegistry
private abbrev F := ZMod SP1Prime

/-- Registered observer roles replaced in place. -/
def packetComponents : List (Component F) :=
  [ReadbackSupply.component,WriteProbe.component,WritePacket.component,WriteBuffer.spanComponent,WriteBuffer.wordComponent]

variable (ctx : InstalledAssembly.Context)

private theorem gap_drop (n : ℕ) (later : 3 ≤ n) :
    (OrderedGaps.assembly ctx).tables.drop n = (NativeShard.assembly ctx).tables.drop n := by
  let first := OrderedGaps.sourceIds.map (OrderedMemoryGapProviders.component (p := SP1Prime) ctx.source.sail.memorySnapshot)
  change (first ++ (NativeShard.assembly ctx).tables.drop 3).drop n = _
  have size : first.length = 3 := rfl
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,size,List.drop_drop]
  congr 1
  omega

/-- Physical decomposition into the 98 original publishers and clients, the observer, and the immutable declaration. -/
theorem original_components :
    (NativeShard.assembly ctx).tables =
      ((withSources ctx.image ctx.source ctx.target (SP1Clean.HostHintQueueBoundary.initial ctx.target.host.io.hints)).tables ++
        WriteObservationAssembly.tables ctx.source ctx.target) ++ [CommitmentDeclaration.source ctx.commitments] := rfl

attribute [local irreducible] WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing
  WriteObservationAssembly.withCursors WriteObservationAssembly.assembly HostLocalCore.tables LocalCore.tables

/-- Widening the first three memory roles leaves every later registry position intact. -/
theorem ordered_retains {i : ℕ} (later : 3 ≤ i) :
    (OrderedGaps.assembly ctx).tables[i]? = (NativeShard.assembly ctx).tables[i]? := by
  have after := congrArg (fun cs : List (Component F) => cs[0]?) (gap_drop ctx i later)
  simpa only [List.getElem?_drop, Nat.add_zero] using after

/-- Outside the widened prefix, a table is an original supervisor role, its registered
readback publisher, an observation component or the fixed declaration source. -/
theorem ordered_component_cases {i : ℕ} (later : 3 ≤ i) {c : Component F}
    (located : (OrderedGaps.assembly ctx).tables[i]? = some c) :
    (base ctx.image ctx.source ctx.target
      (SP1Clean.HostHintQueueBoundary.initial ctx.target.host.io.hints)).tables[i]? = some c ∨
    (∃ id, WriteSourceRegistry.position id = i ∧ c = WriteSourceRegistry.publisher id) ∨
    c ∈ WriteObservationAssembly.tables ctx.source ctx.target ∨ c = CommitmentDeclaration.source ctx.commitments := by
  rw [ordered_retains ctx later, original_components, List.append_assoc, List.getElem?_append] at located
  split at located
  · rw [WriteSourceRegistry.tables_eq, List.getElem?_mapIdx] at located
    obtain ⟨prior, found, rfl⟩ := Option.map_eq_some_iff.mp located
    unfold WriteSourceRegistry.decorate
    cases selected : sourceAt i with
    | none => exact .inl found
    | some id => exact .inr (.inl ⟨id, position_of_sourceAt selected, rfl⟩)
  · exact .inr (.inr (by simpa only [List.mem_append, List.mem_singleton] using List.mem_of_getElem? located))

private theorem packet_component_window : ((OrderedGaps.assembly ctx).tables.drop 98).take 5 = packetComponents := by
  rw [gap_drop ctx 98 (by decide)]
  let last := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let old := withSources ctx.image ctx.source ctx.target last
  have size : old.tables.length = 98 := by
    rw [show old.tables = (base ctx.image ctx.source ctx.target last).tables.mapIdx decorate from WriteSourceRegistry.tables_eq ..,List.length_mapIdx,base_length]
  rw [original_components,List.append_assoc,List.drop_left' size]
  rfl

/-- Every replaced observer role is already present on the ordered shard. -/
theorem packet_registered {c : Component F} (listed : c ∈ packetComponents) : c ∈ (OrderedGaps.assembly ctx).tables := by
  rw [← packet_component_window ctx] at listed
  exact List.mem_of_mem_drop (List.mem_of_mem_take listed)

/-- The five original packet roles also occur on the endpoint layout before the gap
publishers are introduced. -/
theorem packet_in_native {c : Component F} (listed : c ∈ packetComponents) : c ∈ (NativeShard.assembly ctx).tables := by
  rw [← packet_component_window ctx,gap_drop ctx 98 (by decide)] at listed
  exact List.mem_of_mem_drop (List.mem_of_mem_take listed)

/-- The five observer roles in the original ordered inventory, before any suffix is appended. -/
def packetWindow : TableWindow (OrderedGaps.assembly ctx).tables packetComponents where
  start := 98
  count := 5
  inside := by rw [OrderedGaps.table_count]; decide
  registered := packet_component_window ctx

theorem original_packet_window (w : EnsembleWitness (OrderedGaps.assembly ctx)) :
    ((w.tables.drop 98).take 5).map Table.component = packetComponents :=
  (packetWindow ctx).original w

/-- Use the five new original-role arrays, then append the two new canonical tables. -/
def install (w : EnsembleWitness (OrderedGaps.assembly ctx))
    (block extraRows : List (Table F)) (registered : block.map Table.component = packetComponents)
    (suffix : extraRows.map Table.component = extra ctx) : EnsembleWitness (assembly ctx) :=
  EnsembleWitness.ofTables _ ((packetWindow ctx).fill w block ++ extraRows) w.publicInput (by
    rw [(appended ctx).tables, List.map_append, suffix, (packetWindow ctx).components w block registered])

/-- The two appended components and the widened incoming providers preserve lookup freedom. -/
theorem spatial_lookupFree : LookupFree (assembly ctx).tables := by
  rw [(appended ctx).tables]
  apply (OrderedGaps.lookupFree ctx (NativeShard.endpoint_lookup_free ctx)).append
  apply LookupFree.cons _ (LookupFree.cons _ LookupFree.nil)
  · apply Component.lookups_eq_nil_of_main
    exact Guarded.main_lookups _ (QuietOpening.guardSupported _)
  · rw [Component.lookups_eq]
    rfl

/-- All checks on the five replaced roles and the two appended roles survive installation
beside the checked tables outside the packet window. -/
theorem install_constraints (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F))
    (registered suffix) (prior : w.Constraints) (checked : ∀ t ∈ block ++ extraRows, t.Constraints) :
    (install ctx w block extraRows registered suffix).Constraints := by
  unfold install
  apply EnsembleWitness.ofTables_constraints (spatial_lookupFree ctx)
  intro t used
  rcases List.mem_append.mp used with retained | new
  · exact (packetWindow ctx).constraints w block prior
      (fun row member => checked row (List.mem_append_left _ member)) t retained
  · exact checked t (List.mem_append_right _ new)

theorem install_arrays (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F)) (registered suffix) :
    (install ctx w block extraRows registered suffix).tables.map Table.table =
      ((packetWindow ctx).fill w block ++ extraRows).map Table.table := by
  simp only [install,EnsembleWitness.ofTables_tables,withDerivedData_map_table]

theorem install_header (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F)) (registered suffix) :
    (install ctx w block extraRows registered suffix).publicInput = w.publicInput := by
  simp only [install,EnsembleWitness.ofTables_publicInput]

private theorem filled_ledger (w : EnsembleWitness (OrderedGaps.assembly ctx))
    (block extraRows : List (Table F)) (registered suffix) (ch : RawChannel F) :
    (install ctx w block extraRows registered suffix).interactionsWith ch = w.verifierInteractionsWith ch ++
      (((packetWindow ctx).fill w block).flatMap (·.interactionsWith ch) ++ extraRows.flatMap (·.interactionsWith ch)) := by
  unfold install
  rw [w.ofTables_ledger (assembly ctx) _ _ (appended ctx).verifier ch, List.flatMap_append]

/-- The full canonical ledger after replacement, in physical order. The verifier
and all untouched roles retain each occurrence, including disabled rows. -/
theorem install_ledger (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F)) (registered suffix)
    (ch : RawChannel F) :
    (install ctx w block extraRows registered suffix).interactionsWith ch = w.verifierInteractionsWith ch ++
      ((w.tables.take 98).flatMap (·.interactionsWith ch) ++ (block.flatMap (·.interactionsWith ch) ++
        (w.tables.drop 103).flatMap (·.interactionsWith ch)) ++ extraRows.flatMap (·.interactionsWith ch)) := by
  have result := filled_ledger ctx w block extraRows registered suffix ch
  rw [TableWindow.fill, List.flatMap_append, List.flatMap_append] at result
  exact result

/-- Replacing the five packet roles preserves the complete earlier ledger whenever
those five arrays have the same channel traffic before and after replacement. -/
theorem retain_ledger (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F)) (registered suffix)
    (ch : RawChannel F) (same : ((w.tables.drop 98).take 5).flatMap (·.interactionsWith ch) = block.flatMap (·.interactionsWith ch)) :
    (install ctx w block extraRows registered suffix).interactionsWith ch = w.interactionsWith ch ++ extraRows.flatMap (·.interactionsWith ch) := by
  change _ = (w.verifierInteractionsWith ch ++ w.tables.flatMap (·.interactionsWith ch)) ++ _
  rw [filled_ledger, (packetWindow ctx).ledger_of_eq w block ch same, List.append_assoc]

/-- Replacing the packet and appending two tables leaves every other original array in place. -/
theorem install_retained (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F))
    (registered suffix) (i : ℕ) (inside : i < 118) (outside : i < 98 ∨ 103 ≤ i) :
    ((install ctx w block extraRows registered suffix).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  have size := ((packetWindow ctx).length w block registered).trans
    (w.same_length.symm.trans (OrderedGaps.table_count ctx))
  rw [install_arrays, List.getElem?_map, List.getElem?_append_left (by rwa [size]),
    (packetWindow ctx).retained w block registered outside, List.getElem?_map]

/-- Every earlier publisher and the fixed ROM keep their exact canonical arrays. -/
theorem install_original (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F)) (registered suffix)
    (i : ℕ) (before : i < 98) :
    ((install ctx w block extraRows registered suffix).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  exact install_retained ctx w block extraRows registered suffix i (by omega) (.inl before)

/-- After the original publishers come the replacement, the retained observer tail and the added tables. -/
theorem packet_tail (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F))
    (registered : block.map Table.component = packetComponents) :
    ((packetWindow ctx).fill w block ++ extraRows).drop 98 =
      (block ++ w.tables.drop 103) ++ extraRows := by
  have size := ((packetWindow ctx).length w block registered).trans
    (w.same_length.symm.trans (OrderedGaps.table_count ctx))
  rw [List.drop_append_of_le_length (by rw [size]; decide)]
  exact congrArg (· ++ extraRows) ((packetWindow ctx).drop_fill w block)

/-- Recanonicalization places the five replacement tables' exact physical row arrays in
the original observer window. It also places both new rows after the former 118 tables. -/
theorem install_windows (w : EnsembleWitness (OrderedGaps.assembly ctx)) (block extraRows : List (Table F)) (registered suffix) :
    let actual := (install ctx w block extraRows registered suffix).tables.map Table.table
    (actual.drop 98).take 5 = block.map Table.table ∧ actual.drop 118 = extraRows.map Table.table := by
  intro actual
  have size := ((packetWindow ctx).length w block registered).trans
    (w.same_length.symm.trans (OrderedGaps.table_count ctx))
  have five : block.length = 5 := (packetWindow ctx).block_length block registered
  dsimp only [actual]
  rw [install_arrays]
  constructor
  · rw [← List.map_drop, ← List.map_take, packet_tail ctx w block extraRows registered,
      List.append_assoc, List.take_left' five]
  · rw [← List.map_drop, List.drop_left' size]

/-- Every component between the widened boundary prefix and the appended opening block
keeps its typed position in the spatial registry. -/
theorem retained_at {i : ℕ} (later : 3 ≤ i) (inside : i < 118) :
    (assembly ctx).tables[i]? = (NativeShard.assembly ctx).tables[i]? := by
  rw [(appended ctx).tables, List.getElem?_append_left (by rwa [OrderedGaps.table_count]), ordered_retains ctx later]

/-- The verifier-fixed program ROM remains in slot six beside the installed spatial block. -/
def programSlot : TableSlot (assembly ctx).tables (FixedProgramProvider.Preprocessed.component ctx.image) := by
  apply TableSlot.ofGetElem? (i := 6)
  rw [retained_at ctx (by decide) (by decide)]
  exact (NativeShard.programSlot ctx).lookup

/-- The full spatial and event-counted public registry. -/
def withEventCounter : Ensemble F SP1PublicIO :=
  ProgramCounterInstallation.assembly (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events

theorem withEventCounter_count : (withEventCounter ctx).tables.length = 121 := by
  rw [withEventCounter,ProgramCounterInstallation.table_count,table_count]

/-- The original ROM after publishing events on the spatial installation. -/
def countedProgramSlot : TableSlot (withEventCounter ctx).tables
    (FixedProgramProvider.EventCount.component (ProgramCounterInstallation.name (assembly ctx)) ctx.image) :=
  let slot := programSlot ctx
  let layout := ProgramCounterInstallation.appended (assembly ctx) ctx.image slot ctx.limits.events
  layout.prefixSlot (ProgramCounterInstallation.recordedSlot (assembly ctx) ctx.image slot)

/-- Counting events alters just the program ROM among the existing spatial slots. -/
theorem event_retains {i : ℕ} (inside : i < 120) (other : i ≠ 6) :
    (withEventCounter ctx).tables[i]? = (assembly ctx).tables[i]? := by
  let old := TableSlot.ofIndex (assembly ctx).tables ⟨i, by rwa [table_count]⟩
  let kept := ProgramCounterInstallation.retainedSlot (assembly ctx) ctx.image (programSlot ctx)
    ctx.limits.events old other.symm
  exact kept.lookup.trans old.lookup.symm

end SP1Clean.Export.NativeShard.SpatialReads
