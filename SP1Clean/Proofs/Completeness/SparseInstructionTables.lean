module

public import SP1Clean.Proofs.Completeness.SparseRows
public import SP1Clean.Proofs.Completeness.MixedInstructionTables
public import SP1Clean.Proofs.Completeness.MixedSyscallTable

/-! # Building the installed ordinary and ECALL tables from sparse tape compilation

A successful chronological compilation determines the input and demand padding of each of the
25 ordinary instruction tables and the ECALL adapter. Raw cells come from Clean's installed
component generators. Exact UInt64 row-index checks are discharged by release execution.
-/

public section

open Clean hiding Table

namespace SP1Clean.TraceGen.SparseTape
open Circuit Air.Flat WitnessGeneration Semantics Machine FormalModel.Shard Soundness

/-- The literal Clean tables whose native inputs are determined by instructions on the tape. -/
structure InstructionTables where
  /-- Original protected instruction tables in registry order. -/
  ordinary : InstructionChipId → Table SP1Field
  /-- The original ECALL-to-host adaptor. -/
  ecall : Table SP1Field

/-- The chip's correctly typed events in chronological order, including repetitions. -/
@[expose] def CompiledTape.bucket (tape : CompiledTape) (id : InstructionChipId) : List id.Event :=
  EventBuckets.ofChronological (tape.rows.filterMap MixedCompiledRow.ordinaryObservation?) id

/-- Generate original rows and padding in all 26 instruction tables. The only possible additional
failure is an actual rounded table height exceeding Clean's row-index type. -/
@[expose] def CompiledTape.instructionTables? (tape : CompiledTape) : Option InstructionTables :=
  if ordinary : ∀ id ∈ InstructionChipId.all, demandHeight (tape.bucket id).length ≤ UInt64.size then
    if ecall : demandHeight (tape.rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length ≤ UInt64.size then
      some ⟨fun id => InstalledInstructionTables.table id (tape.bucket id) (.empty _) (.empty _)
        (ordinary id (InstructionChipId.mem_all id)), MixedSyscallTable.table tape.rows (.empty _) (.empty _) ecall⟩
    else none
  else none

/-- The constructive instruction inventory on any released execution. All generated ordinary and
ECALL arrays satisfy their local constraints and guarantees, with the actual padding and ECALL inputs. -/
theorem instructionTables?_of_release {limits : ResourceLimits} {image : ProgramImage}
    {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (execution : ReleaseAdmissibleExecution limits SP1Prime image source target events) :
    ∃ tape block, compileRows? (policy SP1Prime image) image.program source AccessFrontier.initial events = some tape ∧
      tape.instructionTables? = some block ∧ tape.final.realize = target.realize ∧
      (∀ id, InstalledInstructionTables.Compiled id (tape.bucket id) (block.ordinary id)) ∧
      block.ecall.Constraints ∧ block.ecall.Guarantees ∧
      ∀ evaluation, (HostCallLedger.activeRows block.ecall evaluation).map HostCallLedger.input =
        tape.rows.filterMap MixedCompiledRow.syscallInput? := by
  obtain ⟨rows, out, last, built, route, equal, _, _⟩ := compileRows?_of_admissible execution.1
  let tape : CompiledTape := ⟨rows, out, last⟩
  obtain ⟨obs, reached, _, ready⟩ := releaseAdmissibleExecution_instructionBuckets execution
  rw [routeObservations?, route, Option.map_some, Option.some.injEq] at reached
  subst obs
  obtain ⟨other, seen, fit, checked, guaranteed, _, active⟩ := MixedSyscallTable.of_execution execution.1 (.empty _) (.empty _)
  obtain rfl := Option.some.inj (route.symm.trans seen)
  have ordinary (id : InstructionChipId) (_ : id ∈ InstructionChipId.all) :
      demandHeight (tape.bucket id).length ≤ UInt64.size := (ready id).1
  let block : InstructionTables := ⟨fun id => InstalledInstructionTables.table id (tape.bucket id)
      (.empty _) (.empty _) (ordinary id (InstructionChipId.mem_all id)),
    MixedSyscallTable.table rows (.empty _) (.empty _) fit⟩
  have ecall : demandHeight (tape.rows.filterMap (MixedCompiledRow.syscallInput? (p := SP1Prime))).length ≤ UInt64.size := fit
  refine ⟨tape, block, built, by rw [CompiledTape.instructionTables?, dite_eq_left ordinary, dite_eq_left ecall],
    equal, ?_, checked, guaranteed, active⟩
  intro id
  exact InstalledInstructionTables.compiled id (tape.bucket id)
    (ordinary id (InstructionChipId.mem_all id)) (ready id).2

end SP1Clean.TraceGen.SparseTape
