/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootSlotPackets
import ToClean.Air.DemandHeightInterval

/-! # Dynamic WRITE and immutable hint allocations

The sparse compiler preserves the observer suffix after replacing its packet
front. One dispatch and at most one allocation opening are charged to a WRITE.
Each placement consumes a guest word. The nodes and their seeds agree one
for one, and the shared word walk is paid by all historical hint bytes.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

open WriteEffects WriteEffects.Witness WriteObservationAssembly

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
  (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
  (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

/-- Position relative to the start of the observer tables of each WRITE effect. -/
@[expose] def effectOffset (i : Fin 6) := [5,9,15,16,17,18][i.val]'i.isLt

private def effectBudget (limits : ResourceLimits) (i : Fin 6) : Nat :=
  demandHeight (match i.val with
    | 0 | 2 => writeCalls limits
    | 1 => guestWords limits
    | 3 | 4 => nodeCount limits
    | _ => historicalWords limits)

private def effectRow {entries : List Entry} {source target : HostState}
    (s : SixTables entries source target)
    (cap : EffectFits events entries (.fromEndpoints source target)) (data : ProverData SP1Field) (i : Fin 6) :=
  [requestTable ((inputs entries).dispatches.map Dispatch.request) data cap.requests,
   s.groups data,s.calls data,s.nodes data,s.seeds data,s.words data][i.val]'i.isLt

private theorem placed {entries : List Entry} {source target : ExecutionSnapshot}
    (s : SixTables entries source.host target.host)
    (cap : EffectFits events entries (.fromEndpoints source.host target.host)) (data : ProverData SP1Field)
    (front hints plans : List (Table SP1Field)) (metadata : Table SP1Field) (first : front.length = 5)
    (queue : hints.length = 2) (last : plans.length = 2) (i : Fin 6) :
    ((front ++ fundedSuffix s data (effectMiddle cap data metadata) hints plans).map Table.table)[effectOffset i]? =
      some (effectRow s cap data i).table := by
  obtain ⟨h₁,h₂,rfl⟩ := List.length_eq_two.mp queue
  obtain ⟨p₁,p₂,rfl⟩ := List.length_eq_two.mp last
  rw [List.map_append,List.getElem?_append_right (by rw [List.length_map,first]; fin_cases i <;> decide),
    List.length_map,first]
  fin_cases i <;> rfl

include execution preset in
private theorem effectFits (readers : WriteAllocation.Readers) {entries : List Entry}
    (collected : native? ctx.image ctx.source events readers = some entries)
    (s : SixTables entries ctx.source.host ctx.target.host)
    (cap : EffectFits events entries (.fromEndpoints ctx.source.host ctx.target.host)) (data : ProverData SP1Field)
    (realized : cap.Realized data) (i : Fin 6) :
    (effectRow s cap data i).length ≤ effectBudget ctx.limits i := by
  let bounds := InstalledAssembly.nativeBounds preset
  let run := execution.1.1.mono bounds
  obtain ⟨actual,built,_,observed,_⟩ := native_inputs run readers
  cases Option.some.inj (collected.symm.trans built)
  obtain ⟨calls,probes⟩ := packetBounds (ctx := ctx) execution observed
  obtain ⟨nodes,words⟩ := storedBounds (ctx := ctx) execution bounds readers collected
  fin_cases i
  · exact realized.1.2.2.2.trans_le (demandHeight_mono calls)
  · let rows := entries.flatMap (Entry.placementGroups (.fromEndpoints ctx.source.host ctx.target.host))
    have length := (Table.ofInputs_length (groupComponent (p := SP1Prime)) (guardedRows rows) data
      ((guardedRows_length _).trans_le s.groupFit) (fun _ => trivial)).trans (guardedRows_length _)
    exact length.trans_le (demandHeight_mono ((placementGroups_length _ entries).trans_le probes))
  · have count : (inputs entries).openings.length ≤ (inputs entries).packets.length := by
      simp only [inputs,List.length_map]
      exact List.length_filterMap_le ..
    have length := (Table.ofInputs_length (WriteAllocation.openComponent (p := SP1Prime))
      (guardedRows (inputs entries).openings) data ((guardedRows_length _).trans_le s.openFit)
      (fun _ => trivial)).trans (guardedRows_length _)
    exact length.trans_le (demandHeight_mono (count.trans calls))
  · have length := (Table.ofInputs_length (WriteAllocation.stepComponent (p := SP1Prime))
      (guardedRows (inputs entries).nodes) data ((guardedRows_length _).trans_le s.nodeFit)
      (fun _ => trivial)).trans (guardedRows_length _)
    exact length.trans_le (demandHeight_mono nodes)
  · have count : (inputs entries).contents.length ≤ nodeCount ctx.limits := by
      rw [inputs_seeds,List.length_map]
      exact nodes
    have length := (Table.ofInputs_length (WriteAllocation.Words.seedComponent (p := SP1Prime))
      (guardedRows (inputs entries).contents) data ((guardedRows_length _).trans_le s.seedFit)
      (fun _ => trivial)).trans (guardedRows_length _)
    exact length.trans_le (demandHeight_mono count)
  · let rows := fundedWords (inputs entries).words s.direct
    have size : rows.length = (inputs entries).words.length := fundedWords_length ..
    have fit := (congrArg demandHeight size).trans_le s.wordFit
    have length := (Table.ofInputs_length (WriteAllocation.Words.wordComponent (p := SP1Prime))
      (guardedRows rows) data ((guardedRows_length _).trans_le fit) (fun _ => trivial)).trans (guardedRows_length _)
    exact length.trans_le (demandHeight_mono (size.trans_le words))

include execution preset in
private theorem generated (i : Fin 6) :
    ∃ t : Table SP1Field, ((SparseTape.observedRows execution preset).suffix.map Table.table)[effectOffset i]? = some t.table ∧
      t.length ≤ effectBudget ctx.limits i := by
  let data := ProverData.empty SP1Field
  obtain ⟨_,routed,_,collect,front,madeFront,registered,_,emitted,_,_,_,alloc,paid,_,cap,realized,_,madePlan,_⟩ :=
    WriteObservationAssembly.native_observation_allocation (ctx := ctx) execution preset data (.empty SP1Field)
  have actual := SparseTape.observedRows_suffix execution preset routed collect madeFront emitted paid.toChecked.computed cap madePlan
  have length : front.length = 5 := (List.length_map ..).symm.trans (congrArg List.length registered)
  refine ⟨effectRow alloc cap data i,?_,effectFits (ctx := ctx) execution preset _ emitted alloc cap data realized i⟩
  rw [actual]
  exact placed alloc cap data front _ _ _ length rfl rfl i

include execution preset in
private theorem emitted {t : Table SP1Field} (i : Fin 6)
    (found : ((SparseTape.observedRows execution preset).suffix.map Table.table)[effectOffset i]? = some t.table) :
    ((SparseTape.orderedWitness execution preset).tables.map Table.table)[98 + effectOffset i]? = some t.table := by
  obtain ⟨_,_,_,route,ps,read,_⟩ := SparseTape.observedRows_correct execution preset
  let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
  have kept := observer_cell_retained ctx run route (.empty SP1Field) (.empty SP1Field) ps
    (SparseTape.nativeWitness execution preset) (effectOffset i)
  rw [SparseTape.orderedWitness_eq execution preset route read]
  refine kept.trans ?_
  unfold SparseTape.nativeWitness SparseTape.observedWitness
  exact assembled_suffix_cells (ctx := ctx) execution (.empty SP1Field) _ _ _ found

include execution preset in
private theorem observerHeight {base : EnsembleWitness (SpatialReads.withEventCounter ctx)}
    (computed : countedWitness? execution preset = some base) (i : Fin 6) :
    Height base (98 + effectOffset i) (effectBudget ctx.limits i) := by
  intro h actual
  rw [heightAt base] at actual
  obtain ⟨t,found,bound⟩ := generated execution preset i
  unfold countedWitness? countedBlock? at computed
  obtain ⟨block,_,rfl⟩ := Option.map_eq_some_iff.mp computed
  have same := installed_observer_cells (ctx := ctx) (SparseTape.orderedWitness execution preset) block.val
    block.property.1 block.property.2 (98 + effectOffset i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  rw [same.trans (emitted (t := t) execution preset i found), Option.map_some] at actual
  exact (Option.some.inj actual).symm.trans_le bound

/-- Classification, placement, allocation call, fresh node, seed and word-walk slots. -/
def effect (i : Fin 6) : Rule where
  position := 98 + effectOffset i
  height c := effectBudget c.limits i
  covers := by
    intro c hs w preset built n found
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1
    obtain ⟨_,_,_,_,_,_,computed,_⟩ := SpatialReads.compiled (ctx := ctx) run preset (.empty SP1Field) (.empty SP1Field)
    have retained := (extensions run preset (compileOpened?_rows built) (computed rfl rfl)).1
    have same := retained (98 + effectOffset i) (by omega) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    exact observerHeight (ctx := ctx) run preset (computed rfl rfl) i n (same.symm.trans found)

/-- Each WRITE effect keeps its offset in the observer suffix. -/
theorem effect_position (i : Fin 6) : (effect i).position = 98 + effectOffset i := by rfl

end SP1Clean.Export.BootExecution.SlotCapacity
