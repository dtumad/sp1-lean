module

public import SP1Clean.Export.ElfPublicOutput
public import SP1Clean.FormalModel.Contracts.StockPreprocessing

/-! # Core public records with the supervisor machine key derived from ELF bytes

Setup constructs all public key fields, including the BaseFold preprocessing commitment.
The layout selects the released base or mprotect key type. Both use the same supervisor ROM.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger
open FormalModel
open InstalledAssembly (SP1Field)

/-- Core verifying key with the released KoalaBear preprocessing digest. -/
abbrev SupervisorKey := SP1MachineVerifyingKey SP1Field StockBasefold.Digest

/-- Stock key configuration of a supervisor file. The feature-enabled layout includes the
addresses of the three trap slots if the symbol exists, even without an untrusted heap. -/
@[expose] def supervisorConfig? (file : ByteArray) : SP1PublicValuesLayout → Option (SP1UntrustedConfig SP1Field)
  | .base => some ⟨0,none⟩
  | .mprotect => (Elf.trapContext? file).map fun trap =>
      let slots := Vector.ofFn fun i : Fin 3 =>
        corePc (BitVec.ofNat 64 ((trap.map (fun base => base + 8 * i.val)).getD 0))
      ⟨0,some ⟨if trap.isSome then 1 else 0, slots, .replicate 2 #v[0,0,0]⟩⟩

/-- Precisely the supervisor files whose derived key configuration can appear in a Core
shard. The mprotect AIR disallows a trap handler when the untrusted-program flag is zero. -/
theorem supervisorConfig_airAdmissible {file : ByteArray} {layout : SP1PublicValuesLayout} {cfg : SP1UntrustedConfig SP1Field}
    (got : supervisorConfig? file layout = some cfg) :
    cfg.checkAir layout = true ↔ layout = .base ∨ Elf.trapContext? file = some none := by
  cases layout with
  | base =>
    cases Option.some.inj got
    simp [SP1UntrustedConfig.checkAir]
  | mprotect =>
    cases found : Elf.trapContext? file with
    | none => simp [supervisorConfig?,found] at got
    | some trap =>
      cases trap with
      | none =>
        simp only [supervisorConfig?, found,Option.map_some,Option.some.injEq] at got
        subst cfg
        constructor
        · simp
        · intro _
          decide
      | some addr =>
        simp only [supervisorConfig?, found,Option.map_some,Option.some.injEq] at got
        subst cfg
        simp [SP1UntrustedConfig.checkAir]

/-- Compute the released program key from the supervisor ELF, including static tables and
initialized memory. Setup can fail at ELF loading or during the initial septic sum. -/
@[expose] def elfMachineKey? (file : ByteArray) (layout : SP1PublicValuesLayout) : Option SupervisorKey :=
  (Elf.supervisor? file).bind fun image =>
    (StockProgramSetup.initial? (StockProgramSetup.messages image none)).bind fun start =>
      (supervisorConfig? file layout).map fun config =>
        ⟨corePc image.entry, ⟨start.1.coeffs,start.2.coeffs⟩,
          StockPreprocessing.commitment image, config⟩

/-- Exact characterization of the key produced by setup, on every accepted file. -/
theorem elfMachineKey?_eq_some_iff (file : ByteArray) (layout : SP1PublicValuesLayout) (key : SupervisorKey) :
    elfMachineKey? file layout = some key ↔ ∃ image start, Elf.supervisor? file = some image ∧
      StockProgramSetup.initial? (StockProgramSetup.messages image none) = some start ∧
      key.pc_start = corePc image.entry ∧ StockGlobalSum.coords key.initial_global_cumulative_sum = start ∧
      key.preprocessed_commit = StockPreprocessing.commitment image ∧ supervisorConfig? file layout = some key.untrusted_config := by
  simp only [elfMachineKey?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨image,loaded,start,mem,config,found,rfl⟩
    exact ⟨image,start,loaded,mem,rfl,rfl,rfl,found⟩
  · rintro ⟨image,start,loaded,mem,pc,coords,commit,config⟩
    refine ⟨image,loaded,start,mem,_,config,?_⟩
    cases key with
    | mk keyPc initial keyCommit keyConfig =>
      cases initial
      subst start
      cases pc
      cases commit
      rfl

/-- The public Core checker whose only program parameter is the ELF itself. An application
checking many records can keep the key returned by setup and call the record checker directly. -/
@[expose] def checkElfMachineCore (file : ByteArray) (layout : SP1PublicValuesLayout)
    (experimental : Bool) (input : HostInputs) (target : ExecutionSnapshot) (banks : CommitmentStatement)
    (exit : BitVec 32) (output : Bytes) (status : StockPublicOutput.ExpectedStatus)
    (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array SP1Field)) : Bool :=
  (elfMachineKey? file layout).any fun key =>
    checkElfPublicCore file layout key experimental input target banks exit output status ss chunks raw

/-- Acceptance is exactly the native ELF/public-output check at the unique key of the file.
The accepted record check supplies its boot, trace, per-shard and public-output theorems. -/
theorem checkElfMachineCore_iff (file : ByteArray) (layout : SP1PublicValuesLayout)
    (experimental : Bool) (input : HostInputs) (target : ExecutionSnapshot) (banks : CommitmentStatement)
    (exit : BitVec 32) (output : Bytes) (status : StockPublicOutput.ExpectedStatus)
    (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array SP1Field)) :
    checkElfMachineCore file layout experimental input target banks exit output status ss chunks raw = true ↔
      ∃ key, elfMachineKey? file layout = some key ∧
        checkElfPublicCore file layout key experimental input target banks exit output status ss chunks raw = true :=
  Option.any_eq_true _ _

/-- A supervisor ELF with a declared trap context can only pass the base-layout record checker. -/
theorem checkElfMachineCore_layout {file : ByteArray} {layout : SP1PublicValuesLayout}
    {experimental : Bool} {input : HostInputs} {target : ExecutionSnapshot} {banks : CommitmentStatement}
    {exit : BitVec 32} {output : Bytes} {status : StockPublicOutput.ExpectedStatus}
    {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (checked : checkElfMachineCore file layout experimental input target banks exit output status ss chunks raw = true) :
    layout = .base ∨ Elf.trapContext? file = some none := by
  obtain ⟨key,setup,opened⟩ := (checkElfMachineCore_iff ..).mp checked
  obtain ⟨_,_,_,_,_,_,_,config⟩ := (elfMachineKey?_eq_some_iff ..).mp setup
  apply (supervisorConfig_airAdmissible config).mp
  have elf : checkElfBootCore file layout key experimental input target banks exit ss chunks raw = true :=
    (Bool.and_eq_true_iff.mp opened).2
  obtain ⟨image,_,both⟩ := (Option.any_eq_true ..).mp elf
  have keyed := (checkProgramBootCore_iff ..).mp (Bool.and_eq_true_iff.mp both).1 |>.2
  have boot := (checkKeyedBootCore_iff ..).mp keyed |>.2.1
  obtain ⟨_,_,_,_,_,_,ledger,_⟩ := checkSubmittedCore_sound (Bool.and_eq_true_iff.mp boot).2
  exact (Bool.and_eq_true_iff.mp ledger).1

/-- The recovered execution, SDK output and derived verification key all refer to the
same public file. The commitment is computed before the prover supplies shard data. -/
theorem checkElfMachineCore_sound {file : ByteArray} {layout : SP1PublicValuesLayout}
    {experimental : Bool} {input : HostInputs} {target : ExecutionSnapshot} {banks : CommitmentStatement}
    {exit : BitVec 32} {output : Bytes} {status : StockPublicOutput.ExpectedStatus}
    {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (checked : checkElfMachineCore file layout experimental input target banks exit output status ss chunks raw = true) :
    let events := ss.flatMap SubmittedShard.tape
    target.realize.host.io.publicOutput = output ∧ ∃ image key,
      Elf.supervisor? file = some image ∧ elfMachineKey? file layout = some key ∧
      key.preprocessed_commit = StockPreprocessing.commitment image ∧
      (∃ valid : image.Valid, BootToHalt (policy SP1Prime image) image valid input events.length target.realize exit) ∧
      (sp1Machine SP1Prime image).Trace (image.executionBoot input) events target.realize ∧
      ∃ records, raw.mapM (SP1PublicValues.decode? layout) = some records ∧
        StockPublicOutput.acceptsCore records output status experimental = true ∧
        ∃ interactions, shardInteractions? image (ss.map fun s => (s.context,s.tape)) chunks = some interactions ∧
          List.Forall₂ StockGlobalInteraction.Interactions.Realizes interactions records := by
  obtain ⟨key,setup,opened⟩ := (checkElfMachineCore_iff ..).mp checked
  obtain ⟨image,_,loaded,_,_,_,commit,_⟩ := (elfMachineKey?_eq_some_iff ..).mp setup
  obtain ⟨out,actual,same,halt,trace,records,decoded,_,_,sdk,contributions⟩ := checkElfPublicCore_sound opened
  have eq : actual = image := Option.some.inj (same.symm.trans loaded)
  subst actual
  exact ⟨out,image,key,loaded,setup,commit,halt,trace,records,decoded,sdk,contributions⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
