module

public import SP1Clean.Export.SparseNativeCells
public import SP1Clean.Export.SpatialAllocationCompleteness

/-! # Compiling the ordered and allocation-bound spatial ensembles from public data

The observed compiler supplies one checked set of physical native tables. The ordered
replacement derives its six registered endpoint tables from the same retained retirements.
The spatial, event, resource and seal installations then consume that same input.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Export NativeShard SpatialReads

/-- Construct the ordered spatial prefix from just the context and the event tape. The returned
observation trace and ordered terminals supply the next read block without replay. -/
@[expose] def compileOrdered? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) :
    Option (ObservedRows × OrderedInputs × EnsembleWitness (OrderedGaps.assembly ctx)) := do
  let (actual, base) ← compileObserved? ctx events
  match built : actual.ordered? ctx events with
  | none => none
  | some input =>
    let layout := orderedInputs?_registered ctx events (actual.retirements.flatMap Retirement.memory)
      (observedPackets actual.retirements) (.empty SP1Field) (.empty SP1Field) built
    some (actual,input,input.install ctx layout base)

variable {ctx : InstalledAssembly.Context} {events : List ExecutionEvent}
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset)

/-- Every admitted execution computes the original ordered cells and their shared terminals. -/
theorem compileOrdered?_of_statement :
    compileOrdered? ctx events = some (observedRows execution preset, orderedInputs execution preset, orderedWitness execution preset) := by
  have ordered : (observedRows execution preset).ordered? ctx events = some (orderedInputs execution preset) :=
    (Option.some_get _).symm
  unfold compileOrdered?
  rw [compileObserved?_of_statement execution preset]
  dsimp only [Bind.bind,Option.bind_some]
  split
  · rename_i missing
    rw [ordered] at missing
    contradiction
  · rename_i got built
    cases Option.some.inj (ordered.symm.trans built)
    rfl

/-- Complete the host resource and allocation installations on an already compiled ordered
prefix. Keeping the retained trace available here also feeds the hint occupancy tables. -/
@[expose] def OrderedInputs.allocation? (input : OrderedInputs) (ctx : InstalledAssembly.Context) (events : List ExecutionEvent)
    (actual : ObservedRows) (ordered : EnsembleWitness (OrderedGaps.assembly ctx)) :
    Option (EnsembleWitness (HostResources.withAllocationLimit ctx)) :=
  let counted := countedBlock? ctx ordered (actual.retirements.flatMap Retirement.memory) input.ends
    (WriteBuffer.packetRows events (observedPackets actual.retirements)) (.empty SP1Field)
  (counted.bind (HostResources.fundHost? ctx)).map fun paid =>
    HostResources.sealWitness ctx paid (endQueue actual.outgoing.1)

/-- Compile the 123-table spatial supervisor, including both host resource totals and the
allocation-bound outgoing seal. The only public arguments are the context and event data. -/
@[expose] def compileAllocation? (ctx : InstalledAssembly.Context) (events : List ExecutionEvent) :
    Option (EnsembleWitness (HostResources.withAllocationLimit ctx)) :=
  (compileOrdered? ctx events).bind fun (actual,input,ordered) => input.allocation? ctx events actual ordered

attribute [local irreducible] HostResources.sealWitness HostResources.fundHost? countedBlock? orderedInputs orderedWitness observedRows

/-- The data-only run yields precisely the certified allocation-bound witness and all its
physical funding. The allocator cells are the ones emitted from genuine queue history. -/
theorem compileAllocation?_of_statement :
    let run := execution.1.1.mono (InstalledAssembly.nativeBounds preset)
    ∃ w, compileAllocation? ctx events = some w ∧ CompilerFunding ctx w ∧
      AllocatorOrigin run (.empty SP1Field) ((w.tables.map Table.table)[114]?) := by
  intro run
  obtain ⟨w,funded,made,origin⟩ := HostResources.allocation_compiled_witness ctx execution preset
  refine ⟨w,?_,funded,origin⟩
  rw [← made,compileAllocation?,compileOrdered?_of_statement execution preset]
  rfl

end SP1Clean.TraceGen.SparseTape
