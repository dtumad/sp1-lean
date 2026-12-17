module

public import SP1Clean.Export.ShardGlobalInteractions
public import SP1Clean.Export.KeyedBootCore
public import SP1Clean.Semantics.Execution.Elf

/-! # Core openings from ELF bytes

The loaded image fixes key setup and the canonical boot source of the submitted
shard chain. The single-ensemble native compiler is independent of these checks.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (SP1Field)

/-- Open stock Core records and native shards against a supervisor ELF. The file fixes
the ROM, initialized words, key setup and boot state of the chain. -/
@[expose] def checkElfBootCore {D : Type} (file : ByteArray) (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey SP1Field D)
    (experimental : Bool) (input : HostInputs) (target : ExecutionSnapshot) (banks : CommitmentStatement)
    (exit : BitVec 32) (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array SP1Field)) : Bool :=
  (Elf.supervisor? file).any fun image =>
    checkProgramBootCore layout key none experimental ⟨image,bootSource image input,target,banks,ResourceLimits.native SP1Prime⟩
      input exit ss chunks raw && (raw.mapM (SP1PublicValues.decode? layout)).any (opensShardInteractions image (ss.map fun s => (s.context,s.tape)) chunks)

/-- Acceptance recovers an execution of the file's own ROM and a stock record scan
starting at the recomputed digest of the same file's memory. -/
theorem checkElfBootCore_sound {D : Type} {file : ByteArray} {layout : SP1PublicValuesLayout} {key : SP1MachineVerifyingKey SP1Field D}
    {experimental : Bool} {input : HostInputs} {target : ExecutionSnapshot} {banks : CommitmentStatement}
    {exit : BitVec 32} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (ok : checkElfBootCore file layout key experimental input target banks exit ss chunks raw = true) :
    let events := ss.flatMap SubmittedShard.tape
    ∃ image, Elf.supervisor? file = some image ∧
      (∃ valid : image.Valid, BootToHalt (policy SP1Prime image) image valid input events.length target.realize exit) ∧
      (sp1Machine SP1Prime image).Trace (image.executionBoot input) events target.realize ∧
      ∃ records, raw.mapM (SP1PublicValues.decode? layout) = some records ∧ records.length < 2^24 ∧
        (FormalModel.StockProgramSetup.initial? (FormalModel.StockProgramSetup.messages image none)).bind
          (fun start => FormalModel.StockGlobalSum.scan start records) = some FormalModel.StockGlobalSum.offset ∧
        ∃ interactions, shardInteractions? image (ss.map fun s => (s.context,s.tape)) chunks = some interactions ∧
          List.Forall₂ FormalModel.StockGlobalInteraction.Interactions.Realizes interactions records := by
  unfold checkElfBootCore at ok
  rw [Option.any_eq_true] at ok
  obtain ⟨image,loaded,checked⟩ := ok
  obtain ⟨boot,opened⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨halt,trace,records,decoded,bound,scan⟩ := checkProgramBootCore_sound boot
  rw [decoded,Option.any_some] at opened
  exact ⟨image,loaded,halt,trace,records,decoded,bound,scan,(opensShardInteractions_iff ..).mp opened⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
