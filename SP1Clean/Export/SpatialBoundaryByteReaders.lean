module

public import SP1Clean.Export.SpatialOriginalSlots
import SP1Clean.Export.WriteOriginalByteDirections
import SP1Clean.Export.WriteSparseByteCapacity
public import SP1Clean.Export.OrderedSnapshotCompilation
import SP1Clean.Soundness.HostObservedConsumer
import ToClean.Air.TableEvaluation

/-! # Physical Byte requests of the spatial ordered Memory boundary

The incoming register, RAM and terminal rows retain their original Byte checks when the gap
count is added. The outgoing order terminal uses its own checked generated row. Each complete
Byte ledger is preserved at its physical position through both resource installations.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine TraceGen FormalModel.Shard WriteProbe WriteProbe.SparseBoundary
open SnapshotMemoryEnsemble WriteSourceRegistry
private abbrev supervisor (ctx : InstalledAssembly.Context) := base ctx.image ctx.source ctx.target ctx.rebasedHintQueue

private inductive Role where
  | incoming (source : TableId)
  | terminal

private def Role.index : Role → Fin 98
  | .incoming .registers => 0
  | .incoming .ram => 1
  | .incoming .terminal => 2
  | .terminal => 5

private def Role.original (s : MemorySnapshot) : Role → Component SP1Field
  | .incoming id => (viewFor s id).component
  | .terminal => (OrderedMemoryEnsemble.terminalView OrderedFinalProvider.channelName (by decide)).component

private def Role.component (s : MemorySnapshot) : Role → Component SP1Field
  | .incoming id => OrderedMemoryGapProviders.component s id
  | .terminal => (OrderedMemoryEnsemble.terminalView OrderedFinalProvider.channelName (by decide)).component

private def Role.generated (s : MemorySnapshot) (rows : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (opens : List (QuietOpening.Inputs SP1Field)) : Role → Table SP1Field
  | .incoming .registers => fundedInitial s false rows data (fits false) (openingEdges opens)
  | .incoming .ram => fundedInitial s true rows data (fits true) (openingEdges opens)
  | .incoming .terminal => fundedTerminal s rows data (openingEdges opens)
  | .terminal => terminalTable OrderedFinalProvider.channelName (by decide) rows data

private theorem Role.selected (role : Role) (s : MemorySnapshot) (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits opens) :
    (role.generated s rows data fits opens).component = role.component s := by
  cases role with
  | incoming id =>
    cases id <;> simp only [generated, fundedInitial_component, fundedTerminal_component] <;> rfl
  | terminal => rfl

private theorem Role.small (role : Role) : role.index.val < 6 := by
  cases role with
  | incoming id => cases id <;> decide
  | terminal => decide

private theorem Role.original_at (role : Role) (ctx : InstalledAssembly.Context) :
    (supervisor ctx).tables[role.index.val]? = some (role.original ctx.source.sail.memorySnapshot) := by
  rw [← List.getElem?_take_of_lt role.small,supervisor,WriteSourceRegistry.boundary_prefix]
  cases role with
  | incoming id => cases id <;> rfl
  | terminal => rfl

attribute [local irreducible] NativeShard.assembly OrderedGaps.assembly SpatialReads.assembly
  WriteSourceRegistry.withSources

private theorem Role.registered (role : Role) (ctx : InstalledAssembly.Context) :
    (withCumulativeResources ctx).tables[role.index.val]? = some (role.component ctx.source.sail.memorySnapshot) := by
  have early := role.small
  rw [resource_component_at ctx _ (by omega) (by omega) (by omega),(appended ctx).tables,
    List.getElem?_append_left (by rw [OrderedGaps.table_count]; omega),OrderedGaps.boundary_layout]
  cases role with
  | incoming id => cases id <;> rfl
  | terminal => rfl

private theorem Role.byte_width (role : Role) (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (originalTable ctx w role.index).component.channelWidth Channels.byteChannel.toRaw =
      (role.original ctx.source.sail.memorySnapshot).rowOperations.interactions.countP WriteSparseByteCapacity.onByte := by
  have located := role.registered ctx
  have found : w.tables[role.index.val]? = some (originalTable ctx w role.index) :=
    List.getElem?_eq_getElem (by rw [← w.same_length,withCumulativeResources_count]; have := role.small; omega)
  rw [← w.tables_map_component,List.getElem?_map,found,Option.map_some] at located
  rw [Option.some.inj located]
  refine Eq.trans ?_ (WriteSparseByteCapacity.named_width _ (List.mem_of_getElem? (role.original_at ctx)))
  cases role with
  | incoming id => exact congrArg List.length (OrderedMemoryGapProviders.interactions _ id Channels.byteChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide)))
  | terminal => rfl

/-- The register source has five Byte checks per padded row; both strict-order terminals have one. -/
theorem boundary_source_widths (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    (originalTable ctx w 0).component.channelWidth Channels.byteChannel.toRaw = 5 ∧
    (originalTable ctx w 2).component.channelWidth Channels.byteChannel.toRaw = 1 ∧ (originalTable ctx w 5).component.channelWidth Channels.byteChannel.toRaw = 1 := by
  obtain ⟨reg,_,last⟩ := WriteSparseByteCapacity.register_boundary_sites ctx.source.sail.memorySnapshot
  exact ⟨((Role.incoming .registers).byte_width ctx w).trans reg,((Role.incoming .terminal).byte_width ctx w).trans (last SnapshotMemoryEnsemble.channelName (by decide)),
    (Role.terminal.byte_width ctx w).trans (last OrderedFinalProvider.channelName (by decide))⟩

private theorem Role.reads (role : Role) (ctx : InstalledAssembly.Context) (rows : List (Terminal SP1Field))
    (ordered : rows.Pairwise (fun a b => a.key < b.key)) (valid : ∀ r ∈ rows, r.Valid)
    (data : ProverData SP1Field) (fits opens) :
    WriteByteConsumers.Reads ((role.generated ctx.source.sail.memorySnapshot rows data fits opens).interactionsWith Channels.byteChannel.toRaw) := by
  let s := ctx.source.sail.memorySnapshot
  let t := role.generated s rows data fits opens
  have reg := role.original_at ctx
  have checks : t.Constraints ∧ t.Guarantees := by
    cases role with
    | incoming id =>
      apply gapTables_valid s rows ordered valid data fits opens t
      cases id <;> simp [t,Role.generated,gapTables]
    | terminal => exact terminalTable_valid _ _ rows (fun r inside => (valid r inside).key_lt) data
  have selected : t.component = role.component s := role.selected s rows data fits opens
  have traffic : t.component.operations.interactionsWith Channels.byteChannel.toRaw = (role.original s).operations.interactionsWith Channels.byteChannel.toRaw := by
    rw [selected]
    cases role with
    | incoming id =>
      exact OrderedMemoryGapProviders.interactions s id Channels.byteChannel.toRaw (fun h => Bool.noConfusion (congrArg (fun c => c.name == "SP1Byte") h))
    | terminal => rfl
  refine WriteByteConsumers.of_table t ?_ checks.2 ?_
  · intro row used
    have wide := checks.1 row used
    have old : (role.original s).operations.ConstraintsHold (t.environment row) := by
      rw [selected] at wide
      cases role with
      | incoming id => simpa only [Role.component,Role.original,Operations.ConstraintsHold,
          OrderedMemoryGapProviders.constraints,OrderedMemoryGapProviders.lookups] using wide
      | terminal => exact wide
    apply Operations.channelRequirements_of_interactionsWith_subset _ _ Channels.byteChannel.toRaw (by rw [traffic]) _
      (HostObserved.component_byte_requirements (image := ctx.image) (source := ctx.source) (target := ctx.target)
        (final := ctx.rebasedHintQueue) _ (List.mem_of_getElem? reg) _ old)
  · intro a used
    rw [traffic] at used
    exact WriteOriginalByteDirections.client _ _ _ _ reg (Or.inl (role.small.trans (by decide))) used

private theorem physical_ledger {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 98) (t : Table SP1Field)
    (registered : (withCumulativeResources ctx).tables[i.val]? = some t.component)
    (cells : (w.tables.map Table.table)[i.val]? = some t.table) :
    (originalTable ctx w i).interactionsWith Channels.byteChannel.toRaw = t.interactionsWith Channels.byteChannel.toRaw := by
  have size : i.val < w.tables.length := by rw [← w.same_length,withCumulativeResources_count]; omega
  have found : w.tables[i.val]? = some (originalTable ctx w i) := List.getElem?_eq_getElem size
  rw [← w.tables_map_component,List.getElem?_map,found,Option.map_some] at registered
  rw [List.getElem?_map,found,Option.map_some] at cells
  exact Table.interactionsWith_eq_of_rows _ _ Channels.byteChannel.toRaw (Option.some.inj cells)
    (congrArg (fun c : Component SP1Field => c.operations.interactionsWith Channels.byteChannel.toRaw) (Option.some.inj registered))

/-- The full physical Byte ledgers of the three counted incoming providers and the outgoing
order terminal are servable from the original execution, including every disabled row. -/
theorem compiled_boundary_byte_readers (ctx : InstalledAssembly.Context) {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events) {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (w : EnsembleWitness (NativeShard.assembly ctx)) (block extraRows : List (Table SP1Field)) (registered added) :
    let ordered := OrderedGaps.withSnapshots ctx run routed data hint packets w
    let spatial := install ctx ordered block extraRows registered added
    let counted := ProgramCounterInstallation.compile (assembly ctx) ctx.image (programSlot ctx) spatial ctx.limits.events
    let full := CumulativeInstallation.compile (withEventCounter ctx) (dispatchSlot ctx) counted ctx.limits.readBytes
    ∀ i : Fin 98, i.val < 3 ∨ i.val = 5 → WriteByteConsumers.Reads ((originalTable ctx full i).interactionsWith Channels.byteChannel.toRaw) := by
  intro ordered spatial counted full i selected
  let s := ctx.source.sail.memorySnapshot
  let stream := MixedMemoryHistory.stream ctx.image ctx.source events mixed
  let batch := WriteBuffer.packetRows (p := SP1Prime) events packets
  let keys := registerRequests (!batch.isEmpty)
  let rows := terminals s stream keys data hint
  let layout := MixedMemoryHistory.addresses_in_layout run routed
  let fits := fun ram => terminal_count_fit ram s stream keys layout.canonical data hint
  let opens := QuietOpening.inputs s.memory (QuietWordIntervals.touchedCells stream) (rows.map Terminal.key).toArray batch
  suffices assigned : ∃ role : Role, role.index = i by
    obtain ⟨role,rfl⟩ := assigned
    let t := role.generated s rows data fits opens
    have reg := (role.registered ctx).trans (congrArg some (role.selected s rows data fits opens).symm)
    have found : (ordered.tables.map Table.table)[role.index.val]? = some t.table := by
      unfold ordered OrderedGaps.withSnapshots
      rw [OrderedGaps.install_arrays]
      cases role with
      | incoming id => cases id <;> rfl
      | terminal => rfl
    have after := event_original_cells ctx ordered block extraRows registered added role.index
    have actual := cumulative_original_cells ctx counted role.index
    rw [physical_ledger full role.index t reg (actual.trans (after.trans found))]
    exact role.reads ctx rows (terminals_ordered s stream keys layout.canonical data hint)
      (terminals_valid s stream keys layout data hint) data fits opens
  rcases selected with early | last
  · have whereAt : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases whereAt with reg | ram | endRow
    · exact ⟨.incoming .registers, Fin.ext reg.symm⟩
    · exact ⟨.incoming .ram, Fin.ext ram.symm⟩
    · exact ⟨.incoming .terminal, Fin.ext endRow.symm⟩
  · exact ⟨.terminal, Fin.ext last.symm⟩

end SP1Clean.Export.NativeShard.SpatialReads
