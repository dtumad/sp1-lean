module

public import SP1Clean.Export.BootExecution
public import SP1Clean.FormalModel.ElfBootClaim

/-! # Native witness construction from ELF bytes

Loading fixes the boot image of all 130 native tables. The public statement contains
neither an instruction ROM nor an event tape.
-/

public section

namespace SP1Clean.Export.ElfBoot

open FormalModel Semantics

/-- The decoded public file determines the witness type. A rejected file has no witnesses. -/
@[expose] def Witness : Option BootClaim → Type 1
  | none => PEmpty
  | some b => BootExecution.Witness b

/-- Check an arbitrary native assignment for the decoded boot statement. -/
@[expose] def Witness.check : (b : Option BootClaim) → Witness b → Bool
  | none, _ => false
  | some _, w => BootExecution.Witness.check w

/-- Compile from the private hint suffix for this decoding. -/
@[expose] def Witness.compile? : (b : Option BootClaim) → List Bytes → Option (Witness b)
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
