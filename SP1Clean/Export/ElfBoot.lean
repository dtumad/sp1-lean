import SP1Clean.Export.BootExecution
import SP1Clean.Export.ShardGlobalInteractions
import SP1Clean.Export.KeyedBootCore
import SP1Clean.FormalModel.ElfBootClaim

/-! # Native witness construction and Core openings from ELF bytes

Loading fixes the boot image of all 130 native tables. The public statement contains
neither an instruction ROM nor an event tape. The Core checker also uses the loaded
image for key setup and the canonical boot source of the submitted shard chain.
-/

namespace SP1Clean.Export.ElfBoot

open FormalModel Semantics

/-- The decoded public file determines the witness type. A rejected file has no witnesses. -/
def Witness : Option BootClaim → Type 1
  | none => PEmpty
  | some b => BootExecution.Witness b

/-- Check an arbitrary native assignment for the decoded boot statement. -/
def Witness.check : (b : Option BootClaim) → Witness b → Bool
  | none, _ => false
  | some _, w => BootExecution.Witness.check w

/-- Compile from the private hint suffix for this decoding. -/
def Witness.compile? : (b : Option BootClaim) → List Bytes → Option (Witness b)
  | none, _ => none
  | some c, hs => BootExecution.compile? c hs

/-- The ELF file fixes the native witness type and all its public observations. -/
abbrev check (c : ElfBootClaim) := Witness.check c.resolve?

/-- An executable compiler taking the public file and private hint suffix. -/
abbrev compile? (c : ElfBootClaim) := Witness.compile? c.resolve?

theorem compile?_isSome_iff (c : ElfBootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (hints : List Bytes) : (compile? c hints).isSome = true ↔ c.Executes hints := by
  have complete (o : Option BootClaim) (bounded : ∀ b, o = some b → b.limits.LE InstalledAssembly.fixedProviderPreset) :
      (Witness.compile? o hints).isSome = true ↔ ∃ b, o = some b ∧ b.Executes hints := by
    cases o with
    | none => simp [Witness.compile?]
    | some b => simpa [Witness.compile?,Witness] using BootExecution.compile?_isSome_iff b (bounded b rfl) hints
  apply (complete c.resolve? ?_).trans
  · simp only [ElfBootClaim.resolve?,ElfBootClaim.Executes,Option.map_eq_some_iff]
    grind
  · intro b hb
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact budget

/-- The ELF compiler returns only assignments that pass the arbitrary-witness checker. -/
theorem compile?_accepted {c : ElfBootClaim} {hints : List Bytes} {w : Witness c.resolve?}
    (built : compile? c hints = some w) : check c w = true := by
  have accepted (b : Option BootClaim) (w : Witness b) (ok : Witness.compile? b hints = some w) :
      Witness.check b w = true := by
    cases b with
    | none => contradiction
    | some _ => exact BootExecution.compile?_accepted ok
  exact accepted _ w built

/-- A witness for the file checks exactly when there is a bounded execution with
the claimed HALT status, public output and commitments. -/
theorem language_iff (c : ElfBootClaim) (budget : c.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.Language ↔ ∃ w, check c w = true := by
  rw [c.language_iff_resolve]
  unfold check ElfBootClaim.resolve?
  cases h : Elf.supervisor? c.file with
  | none => simp [Witness.check]
  | some image =>
    simpa [Witness.check,Witness] using BootExecution.language_iff (c.withImage image) budget

end SP1Clean.Export.ElfBoot

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger
open InstalledAssembly (Fp)

/-- Open stock Core records and native shards against a supervisor ELF. The file fixes
the ROM, initialized words, key setup and boot state of the chain. -/
def checkElfBootCore {D : Type} (file : ByteArray) (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey Fp D)
    (experimental : Bool) (input : HostInputs) (target : ExecutionSnapshot) (banks : CommitmentStatement)
    (exit : BitVec 32) (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array Fp)) : Bool :=
  (Elf.supervisor? file).any fun image =>
    checkProgramBootCore layout key none experimental ⟨image,bootSource image input,target,banks,ResourceLimits.native SP1Prime⟩
      input exit ss chunks raw && (raw.mapM (SP1PublicValues.decode? layout)).any (opensShardInteractions image (ss.map fun s => (s.context,s.tape)) chunks)

/-- Acceptance recovers an execution of the file's own ROM and a stock record scan
starting at the recomputed digest of the same file's memory. -/
theorem checkElfBootCore_sound {D : Type} {file : ByteArray} {layout : SP1PublicValuesLayout} {key : SP1MachineVerifyingKey Fp D}
    {experimental : Bool} {input : HostInputs} {target : ExecutionSnapshot} {banks : CommitmentStatement}
    {exit : BitVec 32} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array Fp)}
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
