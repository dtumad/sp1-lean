module

public import SP1Clean.Export.ShardGlobalMemory
public import SP1Clean.FormalModel.Contracts.StockProgramSetup

/-! # Released Core key fields at the native boot boundary

The verifier fixes the key before checking the submitted records. One decoding opens its
entry PC, configuration, initial global sum, every shard contribution and the native witnesses.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Context SP1Field)

/-- Validate the released global curve loop on the same records as the native boot check. -/
@[expose] def checkKeyedBootCore {D : Type} (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey SP1Field D)
    (experimental : Bool) (ctx : Context) (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard)
    (chunks : List Rows) (raw : List (Array SP1Field)) : Bool :=
  key.pc_start == corePc ctx.image.entry && ctx.source.equivalent (bootSource ctx.image input) &&
    ctx.target.host.exitCode == some exit &&
    ((raw.mapM (SP1PublicValues.decode? layout)).any fun records =>
      FormalModel.StockGlobalSum.check key records && opensGlobalRecords layout key.untrusted_config experimental
        ctx (ss.map SubmittedShard.statement) (ss.map SubmittedShard.tape) chunks records) &&
    checkSubmitted ctx.image ctx.commitments ctx.target ctx.source ss

/-- Exact acceptance on the public key and arbitrary submitted arrays, including the strict
shard limit, every partial curve addition and the final equality to the offset point. -/
theorem checkKeyedBootCore_iff {D : Type} (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey SP1Field D)
    (experimental : Bool) (ctx : Context) (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard)
    (chunks : List Rows) (raw : List (Array SP1Field)) :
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
theorem checkKeyedBootCore_sound {D : Type} {layout : SP1PublicValuesLayout} {key : SP1MachineVerifyingKey SP1Field D}
    {experimental : Bool} {ctx : Context} {input : HostInputs} {exit : BitVec 32} {ss : List SubmittedShard}
    {chunks : List Rows} {raw : List (Array SP1Field)}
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

/-- Check a submitted Core chain and recompute the initial global digest from its loaded
image. The untrusted-program flag determines whether page permissions enter setup. -/
@[expose] def checkProgramBootCore {D : Type} (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey SP1Field D)
    (pages : FormalModel.StockProgramSetup.ProtectionImage) (experimental : Bool) (ctx : Context)
    (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard) (chunks : List Rows)
    (raw : List (Array SP1Field)) : Bool :=
  FormalModel.StockProgramSetup.opensSetup ctx.image pages key &&
    checkKeyedBootCore layout key experimental ctx input exit ss chunks raw

/-- Both the setup and the released shard loop bind the same point in the same key.
The input to setup is the image used in the boot execution. -/
theorem checkProgramBootCore_iff {D : Type} (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey SP1Field D)
    (pages : FormalModel.StockProgramSetup.ProtectionImage) (experimental : Bool) (ctx : Context)
    (input : HostInputs) (exit : BitVec 32) (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array SP1Field)) :
    checkProgramBootCore layout key pages experimental ctx input exit ss chunks raw = true ↔
      (key.untrusted_config.enable_untrusted_programs = (if pages.isSome then 1 else 0) ∧
        ∃ points, (FormalModel.StockProgramSetup.messages ctx.image pages).mapM FormalModel.StockGlobalInteraction.lift? = some points ∧
          FormalModel.StockGlobalSum.Represents (FormalModel.StockGlobalSum.coords key.initial_global_cumulative_sum)
            (FormalModel.StockGlobalSum.offsetPoint - points.sum)) ∧
        checkKeyedBootCore layout key experimental ctx input exit ss chunks raw = true := by
  rw [checkProgramBootCore, Bool.and_eq_true, FormalModel.StockProgramSetup.opensSetup_iff]

/-- Acceptance recovers one boot-to-HALT execution. Starting the released shard scan
at the point computed from that execution's loaded image returns the offset. -/
theorem checkProgramBootCore_sound {D : Type} {layout : SP1PublicValuesLayout} {key : SP1MachineVerifyingKey SP1Field D}
    {pages : FormalModel.StockProgramSetup.ProtectionImage} {experimental : Bool} {ctx : Context}
    {input : HostInputs} {exit : BitVec 32} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (ok : checkProgramBootCore layout key pages experimental ctx input exit ss chunks raw = true) :
    let events := ss.flatMap SubmittedShard.tape
    (∃ valid : ctx.image.Valid, BootToHalt (policy SP1Prime ctx.image) ctx.image valid input events.length ctx.target.realize exit) ∧
      (sp1Machine SP1Prime ctx.image).Trace (ctx.image.executionBoot input) events ctx.target.realize ∧
      ∃ records, raw.mapM (SP1PublicValues.decode? layout) = some records ∧ records.length < 2^24 ∧
        (FormalModel.StockProgramSetup.initial? (FormalModel.StockProgramSetup.messages ctx.image pages)).bind
          (fun start => FormalModel.StockGlobalSum.scan start records) = some FormalModel.StockGlobalSum.offset := by
  obtain ⟨⟨_,points⟩,keyed⟩ := (checkProgramBootCore_iff ..).mp ok
  obtain ⟨halt,trace,records,decoded,bound,scan⟩ := checkKeyedBootCore_sound keyed
  exact ⟨halt,trace,records,decoded,bound,by
    rw [(FormalModel.StockProgramSetup.initial?_eq_some_iff _ _).mpr points]
    exact scan⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
