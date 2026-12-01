import SP1Clean.Export.SpatialEventTape
import ToClean.Air.EnsembleCheck

/-! # Raw native AIR verification for a supplied event tape

The same witness supplies the ordered table rows for Clean's raw constraint and signed-channel
checker, and the ECALL observations for mixed-tape verification. The existential statement keeps
the public header and every physical height fixed. Constructing these rows from an execution
is the remaining converse.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.HostResources
open Circuit Air.Flat Semantics Machine

variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HostResources.assembly SpatialReads.assembly NativeShard.assembly

/-- Finite lookup inventory of the allocation-bounded 123-table verifier. -/
def description : EnsembleCheck (withAllocationLimit ctx) where
  lookups := []
  lookups_unique := .nil
  lookups_complete table member _ used := by
    have free : LookupFree (withAllocationLimit ctx).tables :=
      (host_lookupFree ctx).set (HostHintSnapshot.Seal.Allocations.lookups ..) _
    rw [free table member] at used
    exact (List.not_mem_nil used).elim

/-- Check all native constraints, the complete occurrence bound, signed ledgers and the supplied tape. -/
def checkExecution (w : EnsembleWitness (withAllocationLimit ctx)) (events : List ExecutionEvent) : Bool :=
  (description ctx).checkWitness w && checkTape ctx w events

/-- A single Boolean checks the raw witness and the exact execution labels at the complete endpoints. -/
theorem checkExecution_iff (w : EnsembleWitness (withAllocationLimit ctx)) (events : List ExecutionEvent) :
    checkExecution ctx w events = true ↔
      (withAllocationLimit ctx).interactionsFit .logUp w.heights ∧ w.Constraints ∧ w.Balanced .logUp ∧
      ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events ctx.target.realize := by
  rw [checkExecution, Bool.and_eq_true, EnsembleCheck.checkWitness_iff]
  constructor
  · rintro ⟨⟨fit, checked, raw⟩, tape⟩
    exact ⟨fit, checked, raw, (checkTape_iff ctx w checked (w.interactionsFit_of_heights fit) raw events).mp tape⟩
  · rintro ⟨fit, checked, raw, path⟩
    exact ⟨⟨fit, checked, raw⟩, (checkTape_iff ctx w checked (w.interactionsFit_of_heights fit) raw events).mpr path⟩

/-- At every particular header and every particular vector of heights, existential acceptance of a
checked candidate is the raw AIR statement together with execution of exactly those labels. -/
theorem exists_checkExecution_iff (header : SP1PublicIO (ZMod SP1Prime)) (heights : List ℕ) (events : List ExecutionEvent) :
    (∃ w : EnsembleWitness (withAllocationLimit ctx),
      w.publicInput = header ∧ w.heights = heights ∧ checkExecution ctx w events = true) ↔
      (withAllocationLimit ctx).Statement .logUp header heights ∧
      ExecutionPath (FormalModel.Shard.policy SP1Prime ctx.image) ctx.image.program ctx.source.realize events ctx.target.realize := by
  constructor
  · rintro ⟨w, rfl, rfl, accepted⟩
    obtain ⟨fit, checked, raw, path⟩ := (checkExecution_iff ctx w events).mp accepted
    exact ⟨⟨fit, w, rfl, rfl, checked, raw⟩, path⟩
  · rintro ⟨⟨fit, w, rfl, rfl, checked, raw⟩, path⟩
    exact ⟨w, rfl, rfl, (checkExecution_iff ctx w events).mpr ⟨fit, checked, raw, path⟩⟩

end SP1Clean.Export.NativeShard.SpatialReads.HostResources
