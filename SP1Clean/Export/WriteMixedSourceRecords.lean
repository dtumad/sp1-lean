module

public import SP1Clean.Export.WriteMixedSourceAssembly
public import SP1Clean.Export.WriteBoundaryDemand

/-! # Original read-back publishers before canonical installation

The mixed instruction, host, refresh and boundary compilers generate the 31 physical Memory
sources directly. Their ordered signed ledger is independent of the other supervisor generators.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.WriteMixedSourceTables

open Circuit Air.Flat Channels Semantics Soundness TraceGen Machine FormalModel.Shard
open WriteProbe WriteProbe.AccessInventory WriteProbe.SparseBoundary WriteSourceRegistry

section
variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (ResourceLimits.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (finish : HostHintQueue.State SP1Field) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (header : SP1PublicIO SP1Field) (remaining : Remaining image source target finish)

/-- Construct the 31 registered Memory sources of one released execution with both incoming
boundaries and the exact set of addresses requested by its collected WRITE packets. -/
@[expose] noncomputable def ofExecution (packets : List WriteObservations.Packet) : EnsembleWitness (base image source target finish) :=
  build image source target finish rows (HintReadTransfers.history image source events) (heights run routed) data hint remaining
    (MixedMemoryHistory.stream image source events rows) (WriteBoundaryBuild.demandKeys events packets) (MixedMemoryHistory.canonical run.1 routed) header

/-- Canonicalizing the generated table arrays preserves the exact supplied public header. -/
theorem ofExecution_publicInput (packets : List WriteObservations.Packet) :
    (ofExecution run routed finish data hint header remaining packets).publicInput = header := rfl

/-- All generated Memory sources and incoming boundaries satisfy the canonical global constraints.
Other generators certify only the remaining non-Memory slots. -/
theorem ofExecution_constraints (packets : List WriteObservations.Packet)
    (checked : ∀ i absent, let t := (remaining i absent).1; t.Constraints ∧ t.Guarantees) :
    (ofExecution run routed finish data hint header remaining packets).Constraints :=
  WriteBoundaryBuild.build_constraints image source target finish _ _ (MixedMemoryHistory.addresses_in_layout run.1 routed) data hint header _
    (suffix_registered image source target finish rows _ (heights run routed) data hint remaining)
    (fun t present => (suffix_valid image source target finish rows data hint remaining run routed checked t present).1)

end

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (ResourceLimits.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)

/-- The 31 original Memory publishers, assembled from typed chronological rows and the
single ordered terminal inventory shared by both finalizers. -/
@[expose] def sourceTables (rows : List MixedCompiledRow) (words : List (Bool × HintReadWordChip.RowInput SP1Field))
    (fit : Heights rows words) (ends : List (Terminal SP1Field)) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (endFit : ∀ ram, WitnessGeneration.demandHeight (finalInputs ram 0 ends).length ≤ UInt64.size) : Source → Table SP1Field
  | .finalizer ram => finalTable ram ends data (endFit ram)
  | .refresh => table rows words fit data hint .refresh (by decide)
  | .host id => table rows words fit data hint (.host id) (by cases id with
      | ecall => decide
      | word last => cases last <;> decide)
  | .ordinary id => table rows words fit data hint (.ordinary id) (by change 6 ≤ 7 + _; omega)

/-- Compute the rounded-height predicate for the finite registry of native input families. -/
local instance (rows : List MixedCompiledRow) (words : List (Bool × HintReadWordChip.RowInput SP1Field)) :
    Decidable (Heights rows words) :=
  decidable_of_iff
    ((∀ id ∈ InstructionChipId.all, WitnessGeneration.demandHeight (bucket rows id).length ≤ UInt64.size) ∧
      WitnessGeneration.demandHeight (rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length ≤ UInt64.size ∧
      (∀ last, WitnessGeneration.demandHeight (HintReadTransfers.selected last words).length ≤ UInt64.size) ∧
      WitnessGeneration.demandHeight (MixedBumpInput.memoryRows (rows.map MixedCompiledRow.bumpInput)).length ≤ UInt64.size ∧
      WitnessGeneration.demandHeight (MixedBumpInput.stateRows (rows.map MixedCompiledRow.bumpInput)).length ≤ UInt64.size)
    ⟨fun h => ⟨fun id => h.1 id (InstructionChipId.mem_all id), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
     fun h => ⟨fun id _ => h.ordinary id,h.ecall,h.hint,h.memory,h.state⟩⟩

/-- Compile every original Memory publisher from finite rows. The only checked sizes
are the actual rounded heights used to index the emitted tables. -/
@[expose] def sourceTables? (snapshot : MemorySnapshot) (rows : List MixedCompiledRow) (words : List (Bool × HintReadWordChip.RowInput SP1Field))
    (stream : List MemoryHistoryAccess) (requested : List ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    Option (Source → Table SP1Field) :=
  if fit : Heights rows words then
    let ends := terminals snapshot stream requested data hint
    if endFit : ∀ ram, WitnessGeneration.demandHeight (finalInputs ram 0 ends).length ≤ UInt64.size then
      some (sourceTables rows words fit ends data hint endFit)
    else none
  else none

/-- The 31 original read-back providers generated before assembling any other supervisor component. -/
@[expose] noncomputable def sourcesForKeys (requested : List ℕ) : Source → Table SP1Field :=
  let stream := MixedMemoryHistory.stream image source events rows
  sourceTables rows (HintReadTransfers.history image source events) (heights run routed)
    (terminals source.sail.memorySnapshot stream requested data hint) data hint
    (fun ram => terminals_fit ram _ _ _ (MixedMemoryHistory.canonical run.1 routed) data hint)

/-- The released execution supplies every checked height. Each returned table agrees
with the original compiler's array, including both ordered finalizers and refreshes. -/
theorem sourceTables?_of_release (requested : List ℕ) :
    sourceTables? source.sail.memorySnapshot rows (HintReadTransfers.history image source events)
      (MixedMemoryHistory.stream image source events rows) requested data hint = some (sourcesForKeys run routed data hint requested) := by
  let stream := MixedMemoryHistory.stream image source events rows
  let ends := terminals source.sail.memorySnapshot stream requested data hint
  have endFit : ∀ ram, WitnessGeneration.demandHeight (finalInputs ram 0 ends).length ≤ UInt64.size :=
    fun ram => terminals_fit ram _ _ _ (MixedMemoryHistory.canonical run.1 routed) data hint
  dsimp only [ends,stream] at endFit
  simp only [sourceTables?, dite_eq_left (heights run routed), dite_eq_left endFit, sourcesForKeys]

/-- Temporal sources of the point-per-word compiler, including all packet keys in the boundary. -/
@[expose] noncomputable def compiledSource : Source → Table SP1Field :=
  sourcesForKeys run routed data hint (WriteBoundaryBuild.demandKeys events packets)

/-- Exactly the two ordered finalizers precede the post-boundary Memory-source block. -/
theorem finalizer_or_later (id : Source) : (∃ ram, id = .finalizer ram) ∨ 6 ≤ position id := by
  cases id with
  | ordinary i => exact Or.inr (by change 6 ≤ 7 + _; omega)
  | host family => right; cases family with
    | ecall => decide
    | word last => cases last <;> decide
  | refresh => exact Or.inr (by decide)
  | finalizer ram => exact Or.inl ⟨ram,rfl⟩

/-- Every post-boundary entry of the source inventory uses its native bucket constructor. -/
theorem sourcesForKeys_later (requested : List ℕ) (id : Source) (after : 6 ≤ position id) :
    sourcesForKeys run routed data hint requested id = table rows _ (heights run routed) data hint id after := by
  cases id with
  | ordinary id => rfl
  | host family => rfl
  | refresh => rfl
  | finalizer ram => cases ram <;> contradiction

/-- The dense compiler uses the same original post-boundary sources for every packet list. -/
theorem compiledSource_later (id : Source) (after : 6 ≤ position id) :
    compiledSource run routed data hint packets id = table rows _ (heights run routed) data hint id after :=
  sourcesForKeys_later run routed data hint _ id after

/-- Selecting supplementary boundary keys preserves all 31 registered source components. -/
theorem sourcesForKeys_registered (requested : List ℕ) (id : Source) :
    (sourcesForKeys run routed data hint requested id).component = original id := by
  rcases finalizer_or_later id with ⟨ram, rfl⟩ | after
  · rfl
  · rw [sourcesForKeys_later run routed data hint requested id after]
    exact registered rows _ (heights run routed) data hint id after

/-- Every original generated publisher has its registered native component. -/
theorem compiledSource_registered (id : Source) : (compiledSource run routed data hint packets id).component = original id :=
  sourcesForKeys_registered run routed data hint _ id

/-- Each physical row satisfies its original component constraints and channel guarantees
on the same canonical Memory stream for any supplementary boundary keys. -/
theorem sourcesForKeys_valid (requested : List ℕ) (id : Source) :
    let t := sourcesForKeys run routed data hint requested id
    t.Constraints ∧ t.Guarantees := by
  rcases finalizer_or_later id with ⟨ram, rfl⟩ | after
  · exact (compiled_finalizers_valid _ _ _ (MixedMemoryHistory.addresses_in_layout run.1 routed) data hint ram).2
  · rw [sourcesForKeys_later run routed data hint requested id after]
    exact valid run routed data hint id after

/-- Each of the 31 physical publisher tables satisfies its constraints and channel guarantees. -/
theorem compiledSource_valid (id : Source) :
    let t := compiledSource run routed data hint packets id
    t.Constraints ∧ t.Guarantees :=
  sourcesForKeys_valid run routed data hint _ id

variable (finish : HostHintQueue.State SP1Field) (header : SP1PublicIO SP1Field) (remaining : Remaining image source target finish)

/-- Canonicalizing the other supervisor slots leaves all compiled Memory-source arrays intact. -/
theorem compiledSource_rows (id : Source) :
    (raw (ofExecution run routed finish data hint header remaining packets) id).table =
      (compiledSource run routed data hint packets id).table := by
  let fit := heights run routed
  let history := HintReadTransfers.history image source events
  let stream := MixedMemoryHistory.stream image source events rows
  let keys := WriteBoundaryBuild.demandKeys events packets
  let canonical := MixedMemoryHistory.canonical run.1 routed
  let suffix := suffix image source target finish rows history fit data hint remaining
  have registered := suffix_registered image source target finish rows history fit data hint remaining
  rcases finalizer_or_later id with ⟨ram, rfl⟩ | after
  · exact WriteBoundaryBuild.finalizer_rows image source target finish stream keys canonical data hint header suffix registered ram
  · rw [compiledSource_later run routed data hint packets id after]
    exact raw_rows image source target finish rows history fit data hint remaining stream keys canonical header id after

/-- Canonical installation preserves the complete original ledger including order and all zero gates. -/
theorem compiled_records : records (raw (ofExecution run routed finish data hint header remaining packets)) =
    records (compiledSource run routed data hint packets) :=
  records_eq_of_arrays _ _ (compiledSource_rows run routed data hint packets finish header remaining)

end SP1Clean.Export.WriteMixedSourceTables
