/-
Authors: Devon Tuma
-/
import SP1Clean.Export.BootSlotBounds

/-! # Retained WRITE rows and compiler-generated resource checks

The counted packet trace survives the Byte provider rebuild, the resource
receivers and queue extensions except for the singleton seal replaced in
place. The two dynamic resource suffixes count host calls and fresh nodes.
-/

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration
private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly


open HostResources WriteEffects.Witness

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)
  {output : EnsembleWitness (Payload.assembly ctx)} (made : SparseTape.compileBoundary? ctx events = some output)

/-- Total fresh word inventory, including all nodes later consumed. -/
def historicalWords (limits : ResourceLimits) := (limits.boundaryBytes + limits.writeBytes - 125) / 8

/-- Each fresh node stores at least one word. -/
def nodeCount (limits : ResourceLimits) := min limits.allocatedHints (historicalWords limits)

include execution in
theorem storedBounds (bounds : ctx.limits.LE (.native SP1Prime)) (readers : WriteAllocation.Readers)
    {entries : List Entry} (collected : native? ctx.image ctx.source events readers = some entries) :
    (inputs entries).nodes.length ≤ nodeCount ctx.limits ∧ (inputs entries).words.length ≤ historicalWords ctx.limits := by
  have run := execution.1.1.mono bounds
  have allocated := (WriteObservationAssembly.observer_allocation_count run readers collected).le.trans
    (execution.1.1.2.2.1 .allocatedHints)
  have stored := native_node_count run readers collected
  have charged := word_charge execution.1.1 bounds readers collected
  have words : (inputs entries).words.length ≤ historicalWords ctx.limits := by
    unfold historicalWords
    omega
  exact ⟨le_min allocated (stored.trans words),words⟩

/-- Numeric height bounds, irrespective of which provider pass supplied the arrays. -/
def Height {ens : Ensemble Fp SP1PublicIO} (w : EnsembleWitness ens) (i n : Nat) : Prop :=
  ∀ h, w.heights[i]? = some h → h ≤ n

/-- An equality on the authentic physical cells transfers a numeric height bound. -/
theorem sameHeight {a b : Ensemble Fp SP1PublicIO} {x : EnsembleWitness a} {y : EnsembleWitness b} {i : Nat}
    (same : (x.tables.map Table.table)[i]? = (y.tables.map Table.table)[i]?) : x.heights[i]? = y.heights[i]? := by
  have size := congrArg (Option.map List.length) same
  simpa only [EnsembleWitness.heights,List.getElem?_map,Option.map_map,Function.comp_def,Table.length] using size

private theorem hostHeight (w : EnsembleWitness (HostResources.base ctx)) (h : CompilerInputs ctx w) :
    Height (HostResources.compile ctx w h) 121 (2^17) := by
  intro n found
  have shape := congrArg (List.map List.length) (compile_arrays ctx w h)
  simp only [List.map_map,List.map_append] at shape
  change (HostResources.compile ctx w h).heights = w.heights ++ (HostResources.suffix ctx w h).map Table.length at shape
  have size : w.heights.length = 121 := by rw [EnsembleWitness.heights,List.length_map,← w.same_length,withEventCounter_count]
  rw [shape,List.getElem?_append_right size.le,size] at found
  let reads := CumulativeBudget.sourceStamps (readWork ctx w)
  let writes := CumulativeBudget.sourceStamps (hintWork ctx w)
  have length : ((HostResources.suffix ctx w h).map Table.length)[121 - 121]? = some (additionHeight ctx w) := by
    refine congrArg some ?_
    exact (Table.ofInputs_length (CumulativeBudget.additionComponent (p := SP1Prime) (names ctx))
      (CumulativeBudget.hostAdditionRows reads writes) w.data
      ((CumulativeBudget.hostAdditionRows_length reads writes).trans_le ((additionHeight_le ctx w h).trans (by decide)))
      (fun _ => trivial)).trans (CumulativeBudget.hostAdditionRows_length reads writes)
  exact (Option.some.inj (found.symm.trans length)).trans_le (additionHeight_le ctx w h)

private theorem sealCells (w : EnsembleWitness (HostResources.assembly ctx)) (state : HostHintQueue.State Fp)
    (i : Nat) (other : i ≠ 109) :
    ((sealWitness ctx w state).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  unfold sealWitness TableSlot.installTable
  rw [EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.map_set,List.getElem?_set_ne]
  exact Ne.symm other

private theorem peakCells (base : EnsembleWitness (HintPeaks.prior ctx)) (fixed fresh : Table Fp) (reg)
    (i : Nat) (inside : i < 123) :
    (((HintPeaks.appended ctx).extend ((HintPeaks.preserved ctx).symm.transport base) [fixed,fresh] reg).tables.map Table.table)[i]? =
      (base.tables.map Table.table)[i]? := by
  rw [Ensemble.AppendedTables.extend_arrays,Ensemble.SameRows.arrays,List.getElem?_append_left]
  rw [List.length_map,← base.same_length,allocation_table_count]
  exact inside

private theorem peakHeight (base : EnsembleWitness (HintPeaks.prior ctx)) (fixed fresh : Table Fp) (reg) :
    ((HintPeaks.appended ctx).extend ((HintPeaks.preserved ctx).symm.transport base) [fixed,fresh] reg).heights[124]? =
      some fresh.length := by
  have size : base.heights.length = 123 := by
    rw [EnsembleWitness.heights,List.length_map,← base.same_length,allocation_table_count]
  rw [Ensemble.AppendedTables.extend_heights,Ensemble.SameRows.heights,List.getElem?_append_right (by omega),size]
  rfl

include execution preset made in
/-- The funded spatial layout preserves every suffix array except its widened queue seal. -/
theorem extensions {counted : EnsembleWitness (SpatialReads.withEventCounter ctx)}
    (was : countedWitness? execution preset = some counted) :
    (∀ i : Nat, 98 ≤ i → i < 121 → i ≠ 109 → output.heights[i]? = counted.heights[i]?) ∧
    Height output 121 (2^17) ∧ Height output 124 (demandHeight (nodeCount ctx.limits)) := by
  obtain ⟨prior,generated,retained⟩ := compiled_prior_cells made
  obtain ⟨_,_,_,_,base,_,computed,rows⟩ := SpatialReads.compiled (ctx := ctx) execution preset (.empty Fp) (.empty Fp)
  have same := Option.some.inj (was.symm.trans (computed rfl rfl))
  subst counted
  let typed := rows.byteReaders
  let paid := fundedBase ctx base typed
  have enough : CompilerInputs ctx paid := (compiled_inputs (ctx := ctx) execution preset rows).of_rows
    (funded_slot_cells ctx base typed (dispatchSlot ctx) (Or.inr (by change 55 ≤ 106; decide)))
    (funded_slot_cells ctx base typed (hintSlot ctx) (Or.inr (by change 55 ≤ 63; decide)))
  let host := HostResources.compile ctx paid enough
  have computedHost : fundHost? ctx base = some host := by
    simp only [fundHost?,ByteFunding.replace?_of_readers ctx (accountReads base) typed,Bind.bind,Option.bind_some]
    exact compile?_of_inputs ctx paid enough
  let state := SparseTape.endQueue (SparseTape.observedRows execution preset).outgoing.1
  let sealed := sealWitness ctx host state
  have comp : SparseTape.compileAllocation? ctx events = some sealed := by
    rw [SparseTape.compileAllocation?,SparseTape.compileOrdered?_of_statement execution preset,Option.bind_some]
    change (((countedWitness? execution preset).bind (fundHost? ctx)).map _) = some sealed
    rw [computed rfl rfl,Option.bind_some,computedHost,Option.map_some]
  obtain ⟨_,_,_,entries,collected,_⟩ := SparseTape.compileAllocation?_of_statement execution preset
  have peak := SparseTape.compileHintPeaks?_of_allocation execution preset comp collected
  have keep (i : Nat) (inside : i < 125) : output.heights[i]? = prior.heights[i]? :=
    sameHeight (retained i (by rw [← prior.same_length,HintPeaks.table_count]; exact inside))
  have before (i : Nat) (inside : i < 123) (other : i ≠ 109) :
      (output.tables.map Table.table)[i]? = (host.tables.map Table.table)[i]? := by
    rw [retained i (by rw [← prior.same_length,HintPeaks.table_count]; omega),Option.some.inj (generated.symm.trans peak)]
    exact (peakCells (ctx := ctx) sealed _ _ _ i inside).trans (sealCells host state i other)
  refine ⟨?_,?_,?_⟩
  · intro i after inside other
    have index : i < (HostResources.base ctx).tables.length := by rw [withEventCounter_count]; exact inside
    apply sameHeight
    rw [before i (by omega) other,show host.tables.map Table.table = _ from compile_arrays ctx paid enough,
      List.getElem?_append_left (by rw [List.length_map,← paid.same_length]; exact index)]
    exact fundedBase_cells ctx base typed ⟨i,index⟩ (Or.inr (by change 55 ≤ i; omega))
  · intro n found
    rw [sameHeight (before 121 (by decide) (by decide))] at found
    exact hostHeight paid enough n found
  · intro n found
    rw [keep 124 (by decide),Option.some.inj (generated.symm.trans peak)] at found
    let store := (HintQueueReaders.finalCursor (execution.1.1.mono (preset.trans InstalledAssembly.fixedProviderPreset_le_native))).1
    let steps := HintNodeOccupancy.populateSteps store (inputs entries).nodes
    have fit := HintOccupancy.fresh_fits (store := store) execution.1.1 (preset.trans InstalledAssembly.fixedProviderPreset_le_native) _ collected
    have height := (Table.ofInputs_length (HintNodeOccupancy.stepComponent (p := SP1Prime) ctx.limits)
      (guardedRows steps) (.empty Fp) ((guardedRows_length _).trans_le fit) (fun _ => trivial)).trans
      ((guardedRows_length _).trans (HintOccupancy.fresh_height store (inputs entries).nodes))
    have bound := (storedBounds execution (preset.trans InstalledAssembly.fixedProviderPreset_le_native) _ collected).1
    have last : n = (HintOccupancy.freshFor execution.1.1 (preset.trans InstalledAssembly.fixedProviderPreset_le_native)
        _ collected (.empty Fp) store).length := by
      apply Option.some.inj
      exact found.symm.trans (peakHeight (ctx := ctx) sealed _ _ _)
    exact last.trans_le (height.trans_le (demandHeight_mono bound))

/-- The two call headers each carry at most 65,536 charges, rounded together. -/
def charges : Rule where
  position := 121
  height _ := 2^17
  covers := by
    intro c hs w preset built
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨_,_,_,_,_,_,computed,_⟩ := SpatialReads.compiled (ctx := context c w.hints w.native.target) run preset (.empty Fp) (.empty Fp)
    exact (extensions run preset (compileOpened?_rows built) (computed rfl rfl)).2.1

/-- Every fresh suffix check is charged against the same allocated node inventory. -/
def fresh : Rule where
  position := 124
  height c := demandHeight (nodeCount c.limits)
  covers := by
    intro c hs w preset built
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨_,_,_,_,_,_,computed,_⟩ := SpatialReads.compiled (ctx := context c w.hints w.native.target) run preset (.empty Fp) (.empty Fp)
    exact (extensions run preset (compileOpened?_rows built) (computed rfl rfl)).2.2

end SP1Clean.Export.BootExecution.SlotCapacity
