module

public import SP1Clean.Export.OrderedMemoryGapRegistry
public import SP1Clean.Proofs.Completeness.OrderedMemoryGapBalance
import ToClean.Air.AppendedAuthentication

/-! # Installing the gap publishers in the native shard's original Memory slots

The first three components of the public shard are the source snapshot register table,
RAM table and order terminal. Their counted replacements keep those positions, the
remaining 115 components, and the original public verifier.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.OrderedGaps

open Air.Flat Circuit Semantics Soundness WriteProbe WriteProbe.SparseBoundary
open SnapshotMemoryEnsemble OrderedMemoryGapProviders

/-- Gap-counted replacements for the register, RAM and terminal source components, in order. -/
abbrev gapComponents (s : MemorySnapshot) :=
  sourceIds.map (OrderedMemoryGapProviders.component (p := SP1Prime) s)

variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] NativeShard.assembly

/-- Widening a Memory source adds just the rank-pair channel to that source's original channels. -/
theorem provider_channels (s : MemorySnapshot) (id : TableId) {ch : RawChannel SP1Field}
    (used : ch ∈ (OrderedMemoryGapProviders.component s id).circuit.channels) :
    ch ∈ (viewFor s id).component.circuit.channels ∨ ch = OrderedMemoryGap.channel.toRaw := by
  change ch ∈ (viewFor s id).component.circuit.channelsWithGuarantees ++ ((viewFor s id).component.circuit.channelsWithRequirements ++ [OrderedMemoryGap.channel.toRaw]) at used
  change ch ∈ _ ++ _ ∨ _
  simpa only [List.mem_append,List.mem_singleton,or_assoc] using used

/-- The existing Memory components are widened in place. Their register/RAM fixed data,
terminal, original verifier, and every subsequent table keep the same names and order. -/
@[expose] def assembly : Ensemble SP1Field SP1PublicIO :=
  let old := NativeShard.assembly ctx
  let s := ctx.source.sail.memorySnapshot
  { old with
    tables := gapComponents s ++ old.tables.drop 3
    channels := OrderedMemoryGap.channel.toRaw :: old.channels
    unique_channel_names := List.nodup_cons.mpr ⟨fresh ctx,old.unique_channel_names⟩
    unique_names := by
      have same : (gapComponents s).map (·.circuit.name) = (originalComponents s).map (·.circuit.name) := rfl
      rw [List.map_append,same,← show old.tables.take 3 = originalComponents s from original_prefix ctx,← List.map_append,List.take_append_drop]
      exact old.unique_names
    verifier_channels := fun _ used => List.mem_cons_of_mem _ (old.verifier_channels used)
    tables_channels := by
      intro c hc ch used
      rcases List.mem_append.mp hc with head | tail
      · obtain ⟨id,hi,rfl⟩ := List.mem_map.mp head
        rcases provider_channels s id used with prior | rfl
        · have h : (viewFor (p := SP1Prime) s id).component ∈ old.tables.take 3 := by
            rw [original_prefix]; exact List.mem_map_of_mem hi
          exact List.mem_cons_of_mem _ (old.tables_channels _ (List.mem_of_mem_take h) prior)
        · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (old.tables_channels _ (List.mem_of_mem_drop tail) used) }

/-- The complete source and final boundaries remain contiguous in the 118-slot native layout. -/
theorem boundary_layout : (assembly ctx).tables = gapComponents ctx.source.sail.memorySnapshot ++
    (finalComponents ++ (NativeShard.assembly ctx).tables.drop 6) := by
  change gapComponents _ ++ (NativeShard.assembly ctx).tables.drop 3 = _
  apply congrArg (gapComponents ctx.source.sail.memorySnapshot ++ ·)
  have same := congrArg (List.drop 3) (List.take_append_drop 6 (NativeShard.assembly ctx).tables)
  rw [boundary_prefix] at same
  exact same.symm

/-- Replacing these three providers adds no new physical table. -/
theorem table_count : (assembly ctx).tables.length = 118 := by
  change (gapComponents ctx.source.sail.memorySnapshot ++ (NativeShard.assembly ctx).tables.drop 3).length = _
  rw [List.length_append,List.length_drop,NativeShard.table_count]
  rfl

/-- Adding a gap count to each incoming table preserves lookup freedom of the original registry. -/
theorem lookupFree (original : LookupFree (NativeShard.assembly ctx).tables) : LookupFree (assembly ctx).tables := by
  apply LookupFree.append
  · apply LookupFree.map
    intro id member
    rw [OrderedMemoryGapProviders.lookups]
    apply original _ ∘ List.mem_of_mem_take (i := 3)
    rw [original_prefix]
    exact List.mem_map_of_mem member
  · exact fun _ member => original _ (List.mem_of_mem_drop member)

/-- Both original finalizers and their separate terminal are built from precisely the
key inventory of the widened source tables. Their readback publications stay installed. -/
@[expose] def finalTables (rows : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size) :
    List (Table SP1Field) :=
  let finish (ram : Bool) := finalTable ram rows data (by simpa only [finalInputs,orderedInputs_length] using fits ram)
  [AccessInventory.publish (.finalizer false) (finish false) rfl,
    AccessInventory.publish (.finalizer true) (finish true) rfl,
    terminalTable OrderedFinalProvider.channelName (by decide) rows data]

/-- The finalizer rows continue to occupy the original components, including their readbacks. -/
theorem finalTables_components (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) :
    (finalTables rows data fits).map Table.component = finalComponents := rfl

/-- The six physical boundary heights use the same two independently padded counts
in the source and finalizer halves, including their two singleton terminals. -/
theorem finalTables_heights (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) :
    (finalTables rows data fits).map Table.length =
      [WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == false)).length,
       WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == true)).length,1] := by
  change [_,_,1] = _
  congr 1
  · exact finalTable_length false rows data (by simpa only [finalInputs,orderedInputs_length] using fits false)
  · congr 1
    exact finalTable_length true rows data (by simpa only [finalInputs,orderedInputs_length] using fits true)

/-- Replace both original boundary trios together. Later rows and the public header
are rebound to the canonical data derived from this six-table replacement. -/
@[expose] def install (w : EnsembleWitness (NativeShard.assembly ctx))
    (rows : List (Terminal SP1Field)) (data : ProverData SP1Field)
    (fits : ∀ ram : Bool, WitnessGeneration.demandHeight (rows.filter (fun r => r.ram == ram)).length ≤ UInt64.size)
    (openings : List (QuietOpening.Inputs SP1Field)) : EnsembleWitness (assembly ctx) :=
  let funded := gapTables ctx.source.sail.memorySnapshot rows data fits openings
  EnsembleWitness.ofTables (assembly ctx) (funded ++ (finalTables rows data fits ++ w.tables.drop 6)) w.publicInput (by
    rw [boundary_layout,List.map_append,List.map_append,List.map_drop,w.tables_map_component,finalTables_components]
    exact congrArg (· ++ _) (gapTables_components ctx.source.sail.memorySnapshot rows data fits openings))

theorem install_publicInput (w : EnsembleWitness (NativeShard.assembly ctx))
    (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) (openings : List (QuietOpening.Inputs SP1Field)) :
    (install ctx w rows data fits openings).publicInput = w.publicInput := by
  simp only [install,EnsembleWitness.ofTables_publicInput]

/-- All 112 subsequent physical row arrays, including every padding occurrence, are
preserved when the new boundaries occupy their canonical slots. -/
theorem install_arrays (w : EnsembleWitness (NativeShard.assembly ctx))
    (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) (openings : List (QuietOpening.Inputs SP1Field)) :
    (install ctx w rows data fits openings).tables.map Table.table =
      (gapTables ctx.source.sail.memorySnapshot rows data fits openings ++
        (finalTables rows data fits ++ w.tables.drop 6)).map Table.table := by
  simp only [install,EnsembleWitness.ofTables_tables,withDerivedData_map_table]

/-- All gap occurrences of the full installed shard come from its three original
Memory positions. The canonical commitment data retain their exact counted publications. -/
theorem install_ledger (w : EnsembleWitness (NativeShard.assembly ctx))
    (rows : List (Terminal SP1Field)) (data : ProverData SP1Field) (fits) (openings : List (QuietOpening.Inputs SP1Field)) :
    (install ctx w rows data fits openings).interactionsWith OrderedMemoryGap.channel.toRaw =
      (gapTables ctx.source.sail.memorySnapshot rows data fits openings).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) := by
  let next := install ctx w rows data fits openings
  have off : OrderedMemoryGap.channel.toRaw ∉ (NativeShard.assembly ctx).channels := fun used =>
    fresh ctx (List.mem_map_of_mem (f := RawChannel.name) used)
  have old := w.interactionsWith_nil_of_not_registered OrderedMemoryGap.channel.toRaw off
  change w.verifierInteractionsWith OrderedMemoryGap.channel.toRaw ++ w.tables.flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) = [] at old
  have silent := List.append_eq_nil_iff.mp old
  have tail : (w.tables.drop 6).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ used => List.flatMap_eq_nil_iff.mp silent.2 _ (List.mem_of_mem_drop used))
  have quiet : (finalTables rows data fits).flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t used
    apply t.interactionsWith_nil_of_channel_not_mem
    intro member
    apply off
    apply (NativeShard.assembly ctx).tables_channels t.component _ member
    apply List.mem_of_mem_take (i := 6)
    rw [boundary_prefix]
    exact List.mem_append_right _ (finalTables_components rows data fits ▸ List.mem_map_of_mem used)
  have verifier : next.verifierInteractionsWith OrderedMemoryGap.channel.toRaw = w.verifierInteractionsWith OrderedMemoryGap.channel.toRaw := by
    change (NativeShard.assembly ctx).verifierOperations.interactionValuesWith OrderedMemoryGap.channel.toRaw next.data.publicEnvironment =
      (NativeShard.assembly ctx).verifierOperations.interactionValuesWith OrderedMemoryGap.channel.toRaw w.data.publicEnvironment
    apply Operations.interactionValuesWith_congr
    rfl
  change next.verifierInteractionsWith OrderedMemoryGap.channel.toRaw ++ next.tables.flatMap (·.interactionsWith OrderedMemoryGap.channel.toRaw) = _
  rw [verifier,silent.1,List.nil_append]
  simp only [next,install,EnsembleWitness.ofTables_tables,withDerivedData_interactionsWith,
    List.flatMap_append,tail,quiet,List.append_nil]

end SP1Clean.Export.NativeShard.OrderedGaps
