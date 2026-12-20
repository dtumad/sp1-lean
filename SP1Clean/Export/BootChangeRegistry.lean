/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BoundaryPayloadInstallation
import SP1Clean.Export.FinalMemoryLedgerRegistry
import ToClean.Air.ComputedReadCounts

/-! # Final-memory demand in the complete boot verifier

The later resource and payload installations preserve the original verifier.
Its registered final-memory channel pulls the canonical snapshot difference in
order, at every evaluation environment. The count includes precisely those
pulls, independently of the two physical publisher tables.
-/

public section

open Clean

namespace SP1Clean.Export.BootExecution
open Circuit Air.Flat Semantics NativeShard NativeShard.SpatialReads

variable (ctx : InstalledAssembly.Context)

/-- Final-memory changes remain registered through every verifier extension. -/
theorem change_registered :
    (FinalMemoryChange.channel (p := SP1Prime)).toRaw ∈ (Payload.assembly ctx).channels := by
  exact List.mem_of_getElem? (i := 57) rfl

/-- Every selected interaction is a unit pull for one location of the ordered difference. -/
theorem change_verifier_demand (env : Environment (ZMod SP1Prime)) :
    (Payload.assembly ctx).verifierOperations.interactionValuesWith FinalMemoryChange.channel.toRaw env =
      (ctx.source.sail.memorySnapshot.changes ctx.target.sail.memorySnapshot).map
        (fun loc => FinalMemoryChange.channel.pulledValue (FinalMemoryChange.encode loc)) :=
  FinalMemoryLedgers.verifier ctx .changes env

/-- The installed verifier evaluates the very same ordered list of interactions as
the closed final-memory boundary, including the empty difference. -/
theorem change_verifier (env : Environment (ZMod SP1Prime)) :
    (Payload.assembly ctx).verifierOperations.interactionValuesWith FinalMemoryChange.channel.toRaw env =
      (FinalMemoryChangeBoundary.closed (p := SP1Prime) ctx.source.sail.memorySnapshot ctx.target.sail.memorySnapshot).operations.interactionValuesWith
        FinalMemoryChange.channel.toRaw env := by
  rw [change_verifier_demand]
  simp only [ClosedVerifier.operations,FinalMemoryChangeBoundary.closed,FinalMemoryChangeBoundary.circuit,
    FinalMemoryChangeBoundary.values,↓reduceIte,List.map_map,Function.comp_def]

attribute [local irreducible] Payload.assembly

/-- Selecting the executable ledger by channel name preserves every demanded key. -/
theorem change_verifier_by_name (env : Environment (ZMod SP1Prime)) :
    ((Payload.assembly ctx).verifierOperations.interactionValues env).filter
      (fun i => i.channel.name == (FinalMemoryChange.channel (p := SP1Prime)).name) =
      (ctx.source.sail.memorySnapshot.changes ctx.target.sail.memorySnapshot).map
        (fun loc => FinalMemoryChange.channel.pulledValue (FinalMemoryChange.encode loc)) := by
  exact ((Payload.assembly ctx).verifier_filter_name _ env (change_registered ctx)).trans (change_verifier_demand ctx env)

/-- One unit pull per changed tagged location in the evaluated verifier ledger. -/
theorem change_verifier_length (env : Environment (ZMod SP1Prime)) :
    ((Payload.assembly ctx).verifierOperations.interactionValuesWith FinalMemoryChange.channel.toRaw env).length =
      (ctx.source.sail.memorySnapshot.changes ctx.target.sail.memorySnapshot).length := by
  rw [change_verifier_demand,List.length_map]

/-- The raw interaction inventory used for the LogUp size check has this exact length. -/
theorem change_verifier_count :
    (Payload.assembly ctx).verifierOperations.interactions.countP
      (fun i => i.channel.name == (FinalMemoryChange.channel (p := SP1Prime)).name) =
      (ctx.source.sail.memorySnapshot.changes ctx.target.sail.memorySnapshot).length := by
  let env := Environment.fromArray (#[] : Array (ZMod SP1Prime)) (.empty _)
  have length := congrArg List.length (change_verifier_by_name ctx env)
  simpa only [Operations.interactionValues,← List.countP_eq_length_filter,List.countP_map,
    Function.comp_def,AbstractInteraction.eval_channel,List.length_map] using length

end SP1Clean.Export.BootExecution
