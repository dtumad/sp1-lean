import SP1Clean.Export.BoundaryPayloadCompleteness
import SP1Clean.Export.BoundaryPayloadSoundness
import SP1Clean.Soundness.Shard.Contract

/-! # The native AIR ensemble realizes the supported RISC-V execution paths

A public statement fixes complete local endpoints, the guest image and the
immutable commitment declaration. The unrestricted raw soundness theorem and
the explicit compiler meet at the release encoding and installed shard preset.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics Machine FormalModel.Shard
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] assembly HintPeaks.assembly HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- The public compiler interface returns a generated witness after checking its
header and exact supplied tape. The underlying unfiltered generation succeeds on
every admitted input by `complete`. -/
def checkedCompiler (header : SP1PublicIO F) (events : List ExecutionEvent) : Option (EnsembleWitness (assembly ctx)) := do
  let witness ← TraceGen.SparseTape.compileBoundary? ctx events
  if ProvableType.toElements witness.publicInput = ProvableType.toElements header ∧ checkExecution ctx witness events = true then
    some witness
  else none

/-- Raw acceptance binds the actual public header and an admissible complete PolyFun trace. -/
theorem soundnessTarget : Soundness.Shard.SoundnessTarget (assembly ctx) ctx.limits ctx.commitments ctx.image ctx.source ctx.target := by
  intro header heights _ raw
  obtain ⟨events,facts,run⟩ := soundness ctx raw
  exact ⟨events,Soundness.Shard.interpretation_iff.mpr ⟨facts.header_eq,run⟩⟩

/-- A proof-independent compiler for the canonical raw ensemble, with exact labels even on untrusted submissions. -/
def compilerTarget (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    Soundness.Shard.CompilerTarget (assembly ctx) ctx.limits ctx.commitments ctx.image ctx.source ctx.target where
  compile := checkedCompiler ctx
  sound := by
    intro header events w built
    unfold checkedCompiler at built
    cases produced : TraceGen.SparseTape.compileBoundary? ctx events with
    | none => simp [produced] at built
    | some generated =>
      rw [produced] at built
      change (if ProvableType.toElements generated.publicInput = ProvableType.toElements header ∧
        checkExecution ctx generated events = true then some generated else none) = some w at built
      split at built
      next good =>
        obtain rfl := Option.some.inj built
        have head := ProvableType.toElements_inj_iff.mp good.1
        obtain ⟨fit,ok,paid,path⟩ := (checkExecution_iff ctx generated events).mp good.2
        have valid : generated.Valid .logUp header := ⟨fit,head,ok,paid⟩
        obtain ⟨actual,facts,release⟩ := soundness ctx valid.statement
        have same := (facts.executes.2.deterministic_of_final_clock path rfl).1
        exact ⟨Soundness.Shard.interpretation_iff.mpr ⟨facts.header_eq,same ▸ release⟩,valid⟩
      next => contradiction
  complete := by
    intro header events semantic
    obtain ⟨header_eq,run⟩ := Soundness.Shard.interpretation_iff.mp semantic
    change header = ctx.header at header_eq
    subst header
    obtain ⟨w,built,head,ok⟩ := complete ctx run preset
    exact ⟨w,by simp [checkedCompiler,built,head,ok]⟩

/-- The 130-table native AIR realizes the labeled machine that takes the complete Sail/host/clock transition. -/
def realizes (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) :
    Realizes (sp1Machine SP1Prime ctx.image) (assembly ctx) .logUp (Soundness.Shard.boundary ctx.source ctx.target)
      (Soundness.Shard.admissible ctx.limits ctx.commitments ctx.image ctx.source ctx.target) :=
  ⟨soundnessTarget ctx,compilerTarget ctx preset⟩

/-- A single native formal ensemble bundling raw soundness and constructive completeness. -/
def formalEnsemble (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) : CompleteEnsemble F SP1PublicIO .logUp :=
  (compilerTarget ctx preset).toCompleteEnsemble (soundnessTarget ctx)

/-- For a fixed submitted event tape, some physical witness checks at the claimed header
exactly when that header and that execution satisfy the complete release statement. -/
theorem exact_execution (preset : ctx.limits.LE InstalledAssembly.fixedProviderPreset) (header : SP1PublicIO F)
    (events : List ExecutionEvent) :
    (∃ w : EnsembleWitness (assembly ctx), w.publicInput = header ∧ checkExecution ctx w events = true) ↔
      header = ctx.header ∧ ReleaseStatementExecution ctx.limits SP1Prime ctx.commitments ctx.image ctx.source ctx.target events := by
  constructor
  · rintro ⟨w,head,checked⟩
    obtain ⟨fit,ok,paid,path⟩ := (checkExecution_iff ctx w events).mp checked
    obtain ⟨_,facts,release⟩ := soundness ctx (heights := w.heights) ⟨fit,w,head,rfl,ok,paid⟩
    exact ⟨facts.header_eq,(facts.executes.2.deterministic_of_final_clock path rfl).1 ▸ release⟩
  · rintro ⟨rfl,run⟩
    obtain ⟨w,_,head,ok⟩ := complete ctx run preset
    exact ⟨w,head,ok⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
