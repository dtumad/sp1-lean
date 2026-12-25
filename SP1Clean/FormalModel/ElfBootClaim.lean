module

public import SP1Clean.FormalModel.BootClaim
public import SP1Clean.Semantics.Execution.Elf

/-! # Bounded supervisor execution of an ELF file

The public statement supplies the file bytes. Its execution relation uses the program
decoded from those bytes, the original public inputs and a private hint suffix.
-/

public section

namespace SP1Clean.FormalModel

open Semantics Machine Shard

/-- The program representation of a supervisor ELF boot statement is the file itself. -/
structure ElfBootClaim where
  /-- Complete ELF file. -/
  file : ByteArray
  /-- Public hint prefix and external hook replies. -/
  publicInputs : HostInputs
  /-- Inclusive execution budgets. -/
  limits : ResourceLimits
  /-- Required HALT status. -/
  exitCode : BitVec 32
  /-- Required public-values bytes. -/
  output : Bytes
  /-- Public and deferred commitment declarations. -/
  commitments : CommitmentStatement

namespace ElfBootClaim

/-- Install the loaded image into the native boot statement while preserving every public field. -/
@[expose] def withImage (c : ElfBootClaim) (image : ProgramImage) : BootClaim :=
  ⟨image,c.publicInputs,c.limits,c.exitCode,c.output,c.commitments⟩

/-- Resolve the executable once without changing any public observations. -/
@[expose] def resolve? (c : ElfBootClaim) : Option BootClaim :=
  (Elf.supervisor? c.file).map c.withImage

/-- A private hint suffix witnesses an actual bounded execution of this file. -/
@[expose] def Executes (c : ElfBootClaim) (hints : List Bytes) : Prop :=
  ∃ image, Elf.supervisor? c.file = some image ∧ (c.withImage image : BootClaim).Executes hints

/-- The public ELF statement admits some private initial input. -/
@[expose] def Language (c : ElfBootClaim) : Prop := ∃ hints, c.Executes hints

theorem language_iff_resolve (c : ElfBootClaim) :
    c.Language ↔ ∃ b, c.resolve? = some b ∧ b.Language := by
  simp only [Language,Executes,resolve?,Option.map_eq_some_iff,BootClaim.Language]
  grind

end ElfBootClaim
end SP1Clean.FormalModel
