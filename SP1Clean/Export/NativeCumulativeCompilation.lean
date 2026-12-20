module

public import SP1Clean.Export.NativeCumulativeSoundness
public import SP1Clean.Export.CumulativeStatement
import SP1Clean.Semantics.Execution.ClockDeterminacy

/-! # Lifting the funded event-counted native shard to the physical read verifier

The original stream cursor already pays the exact new occurrence capacity. The
placement lane inventory establishes the natural width of all reads. Determinism at
the complete initial state and final clock identifies the physical witness's recovered
tape with the intended execution, which supplies the arbitrary public read ceiling.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat CumulativeBudget Semantics Machine Soundness FormalModel.Shard WriteEffects WriteObservationAssembly

local instance : Fact (2 < SP1Prime) := ⟨by decide⟩
attribute [local instance 2000] FiniteField.instDecidableEq
variable {ctx : InstalledAssembly.Context}

attribute [local irreducible] WriteObservationAssembly.preprocessing WriteObservationAssembly.withCursors
  WriteObservationAssembly.assembly WriteSourceRegistry.withSources WriteSourceRegistry.base
  SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views HostLocalCore.tables LocalCore.tables

/-- Original paid placement and cursor inventories supply all representation and occurrence
bounds needed to build the cumulative installation, including arbitrary physical padding. -/
theorem original_read_capacity (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (∀ r ∈ CumulativeInstallation.sourceRows _ (eventDispatchSlot ctx) w, r.2 = 1 → Address.Bounded r.1.payloadLength) ∧
    2*(((eventDispatchSlot ctx).table w).table.length+1) < SP1Prime := by
  obtain ⟨ok,room,paid⟩ := originalObserver_valid w checked fit raw
  let obs := originalObserver w
  have fact := native_dispatch_input_facts obs ok room paid.effects
  have rows := event_dispatch_rows w
  constructor
  · rw [rows]
    intro r mem active
    obtain ⟨_,_,_,_,_,_,_,_,_,sum,_⟩ := (fact r mem).2 active
    exact sum.2.1
  · have size := congrArg List.length rows
    simp only [CumulativeInstallation.sourceRows,guardedInputs,List.length_map] at size
    rw [size]
    exact dispatch_height_fit obs room

/-- A release execution genuinely within the public limits supplies the read budget
of every funded original witness with these endpoints, independently of its construction. -/
theorem original_read_within (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events) :
    activeReads (CumulativeInstallation.readSource _ (eventDispatchSlot ctx) w) ≤ ctx.limits.readBytes := by
  obtain ⟨tape,facts,_,reads⟩ := eventWitness_soundness w checked fit raw
  have same := (facts.executes.2.deterministic_of_final_clock run.1.2 rfl).1
  rw [same] at reads
  have bound := run.2.2.1 .readBytes
  exact (original_read_work w checked fit raw).1.trans_le (reads ▸ bound)

/-- The complete canonical 121-table witness, for an arbitrary funded 119-table base and
a genuine original execution. Every new height, bound, assertion and raw ledger is derived. -/
theorem withCumulativeResources_compile (w : EnsembleWitness (withEventCounter ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) {events : List ExecutionEvent}
    (run : AdmissibleExecution ctx.limits SP1Prime ctx.image ctx.source ctx.target events) :
    let next := CumulativeInstallation.compile _ (eventDispatchSlot ctx) w ctx.limits.readBytes
    (withCumulativeResources ctx).Statement .logUp w.publicInput next.heights ∧
      next.heights = w.heights ++ [((eventDispatchSlot ctx).table w).table.length,1] := by
  obtain ⟨bounded,room⟩ := original_read_capacity w checked fit raw
  have free := ProgramCounterInstallation.assembly_lookupFree (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events (endpoint_lookup_free ctx)
  exact ⟨CumulativeInstallation.compile_statement _ _ w ctx.limits.readBytes free checked fit raw (original_read_within w checked fit raw run)
    (original_read_work w checked fit raw).2 bounded room,CumulativeInstallation.compile_heights ..⟩

end SP1Clean.Export.NativeShard
