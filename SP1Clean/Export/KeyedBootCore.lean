import SP1Clean.Export.ShardGlobalMemory
import SP1Clean.FormalModel.Contracts.StockGlobalSum

/-! # Released Core key fields at the native boot boundary

The verifier fixes the key before checking the submitted records. One decoding opens its
entry PC, configuration, initial global sum, every shard contribution and the native witnesses.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context Fp)

/-- Validate the released global curve loop on the same records as the native boot check. -/
def checkKeyedBootCore {D : Type} (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey Fp D)
    (experimental : Bool) (ctx : Context) (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard)
    (chunks : List Rows) (raw : List (Array Fp)) : Bool :=
  key.pc_start == corePc ctx.image.entry && ctx.source.equivalent (bootSource ctx.image input) &&
    ctx.target.host.exitCode == some exit &&
    ((raw.mapM (SP1PublicValues.decode? layout)).any fun records =>
      FormalModel.StockGlobalSum.check key records && opensGlobalRecords layout key.untrusted_config experimental
        ctx (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) chunks records) &&
    checkSubmitted ctx.image ctx.commitments ctx.target ctx.source ss

/-- Exact acceptance on the public key and arbitrary submitted arrays, including the strict
shard limit, every partial curve addition and the final equality to the offset point. -/
theorem checkKeyedBootCore_iff {D : Type} (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey Fp D)
    (experimental : Bool) (ctx : Context) (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard)
    (chunks : List Rows) (raw : List (Array Fp)) :
    checkKeyedBootCore layout key experimental ctx input exit ss chunks raw = true ↔
      key.pc_start = corePc ctx.image.entry ∧
      checkBootCore layout key.untrusted_config experimental ctx input exit ss chunks raw = true ∧
      ∃ records, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        records.length < 2^24 ∧ FormalModel.StockGlobalSum.scan
          (FormalModel.StockGlobalSum.coords key.initial_global_cumulative_sum) records = some FormalModel.StockGlobalSum.offset := by
  unfold checkKeyedBootCore checkBootCore checkSubmittedCore checkGlobalOpenings
  cases raw.mapM (SP1PublicValues.decode? layout) <;>
    simp [Option.any, FormalModel.StockGlobalSum.check_iff, and_assoc, and_left_comm, and_comm]

/-- A passing key-based opening gives the exact tape's boot-to-HALT trace as well as the
released global sum computed from the initial point in the same key. -/
theorem checkKeyedBootCore_sound {D : Type} {layout : SP1PublicValuesLayout} {key : SP1MachineVerifyingKey Fp D}
    {experimental : Bool} {ctx : Context} {input : HostInputs} {exit : BitVec 32} {ss : List SubmittedShard}
    {chunks : List Rows} {raw : List (Array Fp)}
    (ok : checkKeyedBootCore layout key experimental ctx input exit ss chunks raw = true) :
    let events := ss.flatMap SubmittedShard.tape
    (∃ valid : ctx.image.Valid, BootToHalt (policy SP1Prime ctx.image) ctx.image valid input events.length ctx.target.realize exit) ∧
      (sp1Machine SP1Prime ctx.image).Trace (ctx.image.executionBoot input) events ctx.target.realize ∧
      ∃ records, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        records.length < 2^24 ∧ FormalModel.StockGlobalSum.scan (FormalModel.StockGlobalSum.coords key.initial_global_cumulative_sum)
          records = some FormalModel.StockGlobalSum.offset := by
  obtain ⟨_,boot,global⟩ := (checkKeyedBootCore_iff ..).mp ok
  obtain ⟨halt,trace,_⟩ := checkBootCore_sound boot
  exact ⟨halt,trace,global⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
