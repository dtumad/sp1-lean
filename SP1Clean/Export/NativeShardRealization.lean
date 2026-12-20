module

public import SP1Clean.Export.BoundaryPayloadCompleteness
import SP1Clean.Export.BoundaryPayloadSoundness
public import SP1Clean.Soundness.Shard.Contract
import SP1Clean.Semantics.Execution.ClockDeterminacy

/-! # The native AIR ensemble realizes the supported RISC-V execution paths

A public statement fixes complete local endpoints, the guest image and the
immutable commitment declaration. The unrestricted raw soundness theorem and
the explicit compiler meet at the release encoding and installed shard preset.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine FormalModel.Shard
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- The public compiler interface returns a generated witness after checking its
header and exact supplied tape. The underlying unfiltered generation succeeds on
every admitted input by `complete`. -/
@[expose] def checkedCompiler (header : SP1PublicIO SP1Field) (events : List ExecutionEvent) : Option (EnsembleWitness (assembly ctx)) := do
  let witness ← TraceGen.SparseTape.compileBoundary? ctx events
  if ProvableType.toElements witness.publicInput = ProvableType.toElements header ∧ checkExecution ctx witness events = true then
    some witness
  else none

/-- The checked compiler retains the exact generated rows and tests both the
claimed header and the supplied event tape. -/
theorem checkedCompiler_eq_some_iff {header : SP1PublicIO SP1Field} {events : List ExecutionEvent}
    {w : EnsembleWitness (assembly ctx)} :
    checkedCompiler ctx header events = some w ↔
      TraceGen.SparseTape.compileBoundary? ctx events = some w ∧
        w.publicInput = header ∧ checkExecution ctx w events = true := by
  constructor
  · intro built
    unfold checkedCompiler at built
    obtain ⟨generated, made, test⟩ := Option.bind_eq_some_iff.mp built
    split at test
    next ok =>
      cases Option.some.inj test
      exact ⟨made, ProvableType.toElements_inj_iff.mp ok.1, ok.2⟩
    next => contradiction
  · rintro ⟨made, head, checked⟩
    simp [checkedCompiler, made, head, checked]

/-- Arbitrary checked rows recover a release execution on the submitted tape.
The final clock identifies that tape with the one recovered by raw soundness.
This direction needs no bound on the compiler's input. -/
theorem checkExecution_sound {header : SP1PublicIO SP1Field} {events : List ExecutionEvent}
    {w : EnsembleWitness (assembly ctx)} (head : w.publicInput = header)
    (checked : checkExecution ctx w events = true) :
    ExecutionFacts ctx header events ∧
      ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events ∧
      w.Valid .logUp header := by
  obtain ⟨fit, constraints, balanced, path⟩ := (checkExecution_iff ctx w events).mp checked
  have valid : w.Valid .logUp header := ⟨fit, head, constraints, balanced⟩
  obtain ⟨_, facts, release⟩ := soundness ctx valid.statement
  have same := (facts.executes.2.deterministic_of_final_clock path rfl).1
  exact ⟨same ▸ facts, same ▸ release, valid⟩

/-- Raw acceptance binds the actual public header and an admissible complete PolyFun trace. -/
theorem soundnessTarget : Soundness.Shard.SoundnessTarget (assembly ctx) ctx.limits ctx.commitments ctx.image ctx.source ctx.target := by
  intro header heights _ raw
  obtain ⟨events, facts, run⟩ := soundness ctx raw
  exact ⟨events, Soundness.Shard.interpretation_iff.mpr ⟨facts.header_eq, run⟩⟩

/-- A proof-independent compiler for the canonical raw ensemble, with exact labels even on untrusted submissions. -/
@[expose] def compilerTarget (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    Soundness.Shard.CompilerTarget (assembly ctx) ctx.limits ctx.commitments ctx.image ctx.source ctx.target where
  compile := checkedCompiler ctx
  sound := by
    intro header events w built
    obtain ⟨_, head, checked⟩ := (checkedCompiler_eq_some_iff ctx).mp built
    obtain ⟨facts, execution, valid⟩ := checkExecution_sound ctx head checked
    exact ⟨Soundness.Shard.interpretation_iff.mpr ⟨facts.header_eq, execution⟩, valid⟩
  complete := by
    intro header events semantic
    obtain ⟨header_eq, run⟩ := Soundness.Shard.interpretation_iff.mp semantic
    change header = ctx.header at header_eq
    subst header
    obtain ⟨w, built⟩ := complete ctx run preset
    exact ⟨w, (checkedCompiler_eq_some_iff ctx).mpr built⟩

/-- The 130-table native AIR realizes the labeled machine that takes the complete Sail/host/clock transition. -/
@[expose] def realizes (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    Realizes (sp1Machine SP1Prime ctx.image) (assembly ctx) .logUp (Soundness.Shard.boundary ctx.source ctx.target)
      (Soundness.Shard.admissible ctx.limits ctx.commitments ctx.image ctx.source ctx.target) :=
  ⟨soundnessTarget ctx, compilerTarget ctx preset⟩

/-- The sound and complete Clean specification, forgetting the witness compiler. -/
@[expose] def formalEnsemble (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) : CompleteEnsemble SP1Field SP1PublicIO .logUp :=
  (realizes ctx preset).toCompleteEnsemble

/-- For a fixed submitted event tape, some physical witness checks at the claimed header
exactly when that header and that execution satisfy the complete release statement. -/
theorem exact_execution (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (header : SP1PublicIO SP1Field)
    (events : List ExecutionEvent) :
    (∃ w : EnsembleWitness (assembly ctx), w.publicInput = header ∧ checkExecution ctx w events = true) ↔
      header = ctx.header ∧ ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events := by
  constructor
  · rintro ⟨w, head, checked⟩
    obtain ⟨facts, execution, _⟩ := checkExecution_sound ctx head checked
    exact ⟨facts.header_eq, execution⟩
  · rintro ⟨rfl, run⟩
    obtain ⟨w, _, head, ok⟩ := complete ctx run preset
    exact ⟨w, head, ok⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
