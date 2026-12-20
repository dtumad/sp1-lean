module

public import SP1Clean.Export.HintOccupancyFunding
public import SP1Clean.Export.HintOccupancyProjection
public import SP1Clean.Export.SparseSpatialCells

/-! # Computing physical incoming and fresh hint occupancy on the spatial witness

The checked sparse retirement pass supplies every WRITE allocation and the complete immutable
outgoing node store. One installation marks its original allocator rows and appends both
occupancy components. The two height and encoding checks use the actual inputs.
-/

public section

open Clean

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Semantics.HintQueue Machine FormalModel.Shard Soundness
open Export NativeShard SpatialReads WriteEffects.Witness HintNodeOccupancy WitnessGeneration

/-- Chronological WRITE entries with precisely the fresh-node readers from the same sparse run. -/
@[expose] def ObservedRows.entries (raw : ObservedRows) (ctx : InstalledAssembly.Context) : List Entry :=
  writeEntries raw.retirements (freshReads ctx.source ctx.target raw.retirements raw.outgoing.1).readers

/-- Decorate the existing allocator and append the incoming and fresh node occupancy rows. -/
@[expose] def addHintPeaks? (ctx : InstalledAssembly.Context) (base : EnsembleWitness (HintPeaks.prior ctx))
    (entries : List Entry) (store : Store) : Option (EnsembleWitness (HintPeaks.assembly ctx)) :=
  let data := ProverData.empty SP1Field
  let rows := populateSteps store (inputs entries).nodes
  if enc : SourceEncodable ctx.source.host.io.hints then
    if room : demandHeight rows.length ≤ UInt64.size then
      let fixed := HintOccupancy.sourceTableFor ctx.source.host.io.hints entries data enc
      let dynamic := compiledTable ctx.limits rows data room
      some ((HintPeaks.appended ctx).extend ((HintPeaks.preserved ctx).symm.transport base) [fixed,dynamic] (by exact rfl))
    else none
  else none

/-- The data-only 125-table hint occupancy compiler. The ordered, spatial, allocation and
occupancy installations all consume the same sparse retirement pass. -/
@[expose] def compileHintPeaks? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) :
    Option (EnsembleWitness (HintPeaks.assembly ctx)) := do
  let (raw,input,ordered) ← compileOrdered? ctx events
  let base ← input.allocation? ctx events raw ordered
  addHintPeaks? ctx base (raw.entries ctx) raw.outgoing.1.store.1

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

private abbrev run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)

private theorem entries_store {entries : List Entry}
    (made : native? ctx.image ctx.source events (HintQueueReaders.freshDemand (run execution preset)).readers = some entries) :
    let raw := observedRows execution preset
    raw.entries ctx = entries ∧ raw.outgoing.1.store = HintQueueReaders.finalCursor (run execution preset) := by
  intro raw
  obtain ⟨rows,routed,_⟩ := admissibleExecution_routeMixedRows (run execution preset)
  obtain ⟨groups,out,pass,ending,len,cuts⟩ := retirements?_of_admissible (run execution preset) routed
  have same : (groups,out) = (raw.retirements,raw.outgoing) :=
    Option.some.inj (pass.symm.trans (observedRows_retirements execution preset))
  have groupsEq : groups = raw.retirements := congrArg Prod.fst same
  have outEq : out = raw.outgoing := congrArg Prod.snd same
  constructor
  · unfold ObservedRows.entries
    rw [← groupsEq,← outEq,freshReads_of_cuts (run execution preset) ending len cuts]
    exact Option.some.inj ((writeEntries_of_cuts (run execution preset) len cuts _).symm.trans made)
  · rw [← outEq]
    have stored := ending.1.stored
    rw [List.take_length,HintQueueReaders.finalCursor_done (run execution preset)] at stored
    exact (Option.some.inj stored).symm

/-- On the actual allocation-bound witness the public compiler emits precisely the two
funded occupancy tables, including their padding and all source multiplicities. -/
theorem compileHintPeaks?_of_allocation {base : EnsembleWitness (HintPeaks.prior ctx)}
    (compiled : compileAllocation? ctx events = some base) {entries : List Entry}
    (made : native? ctx.image ctx.source events (HintQueueReaders.freshDemand (execution.1.1.mono (InstalledAssembly.nativeBounds preset))).readers = some entries) :
    let n := InstalledAssembly.nativeBounds preset
    let admitted := execution.1.1.mono n
    let data := ProverData.empty SP1Field
    let readers := (HintQueueReaders.freshDemand admitted).readers
    let store := (HintQueueReaders.finalCursor admitted).1
    let fixed := HintOccupancy.sourceTableFor ctx.source.host.io.hints entries data (HintOccupancy.sourceEncodable_of_admissible admitted)
    let dynamic := HintOccupancy.freshFor execution.1.1 n readers made data store
    compileHintPeaks? ctx events = some ((HintPeaks.appended ctx).extend
      ((HintPeaks.preserved ctx).symm.transport base) [fixed,dynamic] (by exact rfl)) := by
  intro n admitted data readers store fixed dynamic
  obtain ⟨sameEntries,sameStore⟩ := entries_store execution preset made
  rw [compileAllocation?,compileOrdered?_of_statement execution preset,Option.bind_some] at compiled
  dsimp only at compiled
  rw [compileHintPeaks?,compileOrdered?_of_statement execution preset]
  dsimp only [Bind.bind,Option.bind_some]
  rw [compiled,Option.bind_some,sameEntries,sameStore,addHintPeaks?]
  rw [dite_eq_left (HintOccupancy.sourceEncodable_of_admissible admitted),
      dite_eq_left (HintOccupancy.fresh_fits (store := store) execution.1.1 n readers made)]
  rfl

end SP1Clean.TraceGen.SparseTape
