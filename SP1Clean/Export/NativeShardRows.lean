module

public import SP1Clean.Export.NativeShardCommitments
public import SP1Clean.Export.WriteFundedByteProviders

/-! # Installing the physical Byte tally into the public mixed-execution shard

The twenty-three original providers are constructed at their original positions from the
typed reads. The full observer and declaration source then share the public header and one
canonical prover data store. Balancing the Byte channel additionally requires identifying
this tally with the complete verifier, supervisor and observer demand.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard

open Circuit Air.Flat Machine Semantics TraceGen Soundness FormalModel.Shard
open WriteObservationAssembly WriteSourceRegistry

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events)
    {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (final : HostHintQueue.State SP1Field) (data : ProverData SP1Field) (hint : ProverHint SP1Field)
    (header : SP1PublicIO SP1Field) (packets : List WriteObservations.Packet)
    (reads : List (Interaction SP1Field)) (typed : WriteByteConsumers.Reads reads)

/-- Use the counted reader support for precisely the 23 Byte slots of the original supervisor. -/
@[expose] noncomputable def supervisorFromReads : EnsembleWitness (base image source target final) :=
  let bank := WriteByteProviderInstallation.ofReaders image source target final data reads (fun i h => (typed i h).2)
  WriteGeneratedByteClients.supervisor run routed final data hint header packets bank

theorem supervisorFromReads_header : (supervisorFromReads run routed final data hint header packets reads typed).publicInput = header := by
  unfold supervisorFromReads WriteGeneratedByteClients.supervisor
  apply WriteMixedSourceTables.ofExecution_publicInput

/-- All original supervisor constraints follow from the generators, including the installed
release Byte components. Both disabled and repeated reader occurrences enter their tally. -/
theorem supervisorFromReads_constraints : (supervisorFromReads run routed final data hint header packets reads typed).Constraints :=
  WriteFundedByteProviders.original_constraints run routed final data hint header packets reads (fun i h => (typed i h).2)

attribute [local irreducible] base preprocessing build withPublicChecks supervisorFromReads statementWitness

variable {ctx : InstalledAssembly.Context}

/-- With the generated observer suffix and the original reader tally installed, every
physical row satisfies its circuit constraints at the canonical public header. -/
theorem compiled_row_constraints
    (execution : ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events)
    (preset : ctx.limits.LE (.native SP1Prime)) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some rows)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (packets : List WriteObservations.Packet)
    (reads : List (Interaction SP1Field)) (typed : WriteByteConsumers.Reads reads)
    (suffix : List (Table SP1Field)) (registered : suffix.map Table.component = tables ctx.source ctx.target)
    (checked : ∀ t ∈ suffix, t.Constraints) :
    let run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events :=
      execution.1.mono preset
    let last := ctx.rebasedHintQueue
    let original := supervisorFromReads run routed last data hint ctx.header packets reads typed
    let observer := withPublicChecks (build original suffix registered)
    let full := statementWitness (ctx := ctx) execution observer data
    full.publicInput = ctx.header ∧ full.Constraints := by
  intro run last original observer full
  constructor
  · exact (statementWitness_header (ctx := ctx) execution observer data).trans
      ((withPublicChecks_publicInput (build original suffix registered)).trans ((build_publicInput original suffix registered).trans
        (supervisorFromReads_header run routed last data hint ctx.header packets reads typed)))
  · apply statementWitness_constraints (ctx := ctx) execution observer data
    apply (withPublicChecks_constraints (build original suffix registered)).mpr
    exact build_constraints original suffix registered
      (supervisorFromReads_constraints run routed last data hint ctx.header packets reads typed) checked

end SP1Clean.Export.NativeShard
