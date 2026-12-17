module

public import SP1Clean.Export.ElfBootCore
public import SP1Clean.FormalModel.Contracts.StockPublicOutput

/-! # Public bytes of an ELF-backed Core execution

The SDK compares a caller's bytes with the digest in the final proof record. The native
execution determines the bytes written to the public-values descriptor. This checker
compares the two on a single accepted ELF-backed shard chain.
-/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload

open Semantics Machine FormalModel.Shard FormalModel.StockMemoryLedger
open FormalModel
open InstalledAssembly (SP1Field)

private theorem decode_last {α β : Type} (f : α → Option β) {raw : List α} {records : List β}
    (decoded : raw.mapM f = some records) : raw.getLast?.bind f = records.getLast? := by
  induction raw using List.reverseRecOn generalizing records with
  | nil => cases decoded; rfl
  | append_singleton xs x _ =>
    simp only [List.mapM_append, List.mapM_cons, List.mapM_nil] at decoded
    cases a : xs.mapM f <;> cases b : f x <;> simp_all
    subst records
    simp

/-- Check that the public bytes are the ones emitted by the recovered guest and the
ones accepted by the stock SDK for the terminal proof record and requested status. -/
@[expose] def checkElfPublicCore {D : Type} (file : ByteArray) (layout : SP1PublicValuesLayout) (key : SP1MachineVerifyingKey SP1Field D)
    (experimental : Bool) (input : HostInputs) (target : ExecutionSnapshot) (banks : CommitmentStatement)
    (exit : BitVec 32) (output : Bytes) (status : StockPublicOutput.ExpectedStatus)
    (ss : List SubmittedShard) (chunks : List Rows) (raw : List (Array SP1Field)) : Bool :=
  target.host.io.publicOutput == output &&
    (raw.getLast?.bind (SP1PublicValues.decode? layout)).any (fun r => (StockPublicOutput.ofCore r).accepts output status experimental) &&
    checkElfBootCore file layout key experimental input target banks exit ss chunks raw

/-- The boot-to-HALT trace outputs exactly the supplied bytes. The SDK accepts those
same bytes on the same decoded records whose curve scan closes from this ELF's initial digest. -/
theorem checkElfPublicCore_sound {D : Type} {file : ByteArray} {layout : SP1PublicValuesLayout} {key : SP1MachineVerifyingKey SP1Field D}
    {experimental : Bool} {input : HostInputs} {target : ExecutionSnapshot} {banks : CommitmentStatement} {exit : BitVec 32}
    {output : Bytes} {status : StockPublicOutput.ExpectedStatus} {ss : List SubmittedShard} {chunks : List Rows} {raw : List (Array SP1Field)}
    (ok : checkElfPublicCore file layout key experimental input target banks exit output status ss chunks raw = true) :
    let events := ss.flatMap SubmittedShard.tape
    target.realize.host.io.publicOutput = output ∧ ∃ image, Elf.supervisor? file = some image ∧
      (∃ valid : image.Valid, BootToHalt (policy SP1Prime image) image valid input events.length target.realize exit) ∧
      (sp1Machine SP1Prime image).Trace (image.executionBoot input) events target.realize ∧
      ∃ records, raw.mapM (SP1PublicValues.decode? layout) = some records ∧ records.length < 2^24 ∧
        (FormalModel.StockProgramSetup.initial? (FormalModel.StockProgramSetup.messages image none)).bind
          (fun start => FormalModel.StockGlobalSum.scan start records) = some FormalModel.StockGlobalSum.offset ∧
        StockPublicOutput.acceptsCore records output status experimental = true ∧
        ∃ interactions, shardInteractions? image (ss.map fun s => (s.context,s.tape)) chunks = some interactions ∧
          List.Forall₂ FormalModel.StockGlobalInteraction.Interactions.Realizes interactions records := by
  simp only [checkElfPublicCore,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨bytes,publicOk⟩,chain⟩ := ok
  obtain ⟨image,loaded,halt,trace,records,decoded,bound,scan,interactions⟩ := checkElfBootCore_sound chain
  rw [decode_last _ decoded] at publicOk
  exact ⟨bytes,image,loaded,halt,trace,records,decoded,bound,scan,publicOk,interactions⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
