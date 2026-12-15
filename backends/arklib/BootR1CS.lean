import SP1Clean.Export.BootTableRelease
import SP1Clean.FormalModel.ElfBootClaim
import CleanArkLib.Assertion

/-! # The boot snapshot assertion in ArkLib's matrix relation

The public boot claim fixes the circuit. All typed fields are private. The remaining
native obligations refer to the very same fields decoded from the ArkLib witness.
-/

namespace SP1Clean.Export.BootSnapshotRelease
open Circuit FormalModel Machine BootExecution CleanArkLib
local instance : DecidableEq (ZMod SP1Prime) := fun a b => FiniteField.instDecidableEq a b

/-- The joint snapshot verifier at the compiler's public release capacities. -/
abbrev releaseCircuit (c : BootClaim) :=
  circuit c (hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c))
    (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true)

private theorem transfer (c : BootClaim) (n b k : Nat) (r : BootProviders.RamCapacity) (regs rows : Nat)
    (system : AssertionR1CS (circuit c (hintCapacity n b k) r regs rows)) :
    let pub := fun _ : Fin 0 => (0 : ZMod SP1Prime)
    let residual := Opens c (n := n) (b := b) (k := k) r regs rows
    (∃ value, residual value ∧ (circuit c (hintCapacity n b k) r regs rows).Spec value) ↔
      ∃ wit : Fin (system.signals - 1) → ZMod SP1Prime,
        residual (system.readInput pub wit) ∧ CleanArkLib.check system.rows pub wit = true := by
  exact system.private_language_with_iff _ (fun value _ => assumptions c (hintCapacity n b k) r regs rows value)

/-- A bounded boot execution exists exactly when one ArkLib witness satisfies the
compiled snapshot equations and opens the residual native boot verifier. -/
theorem r1cs_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (system : AssertionR1CS (releaseCircuit c)) :
    let pub := fun _ : Fin 0 => (0 : ZMod SP1Prime)
    c.Language ↔ ∃ wit : Fin (system.signals - 1) → ZMod SP1Prime,
      Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes) (k := BootProviders.releaseHintWords c)
        (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) (system.readInput pub wit) ∧
        CleanArkLib.check system.rows pub wit = true := by
  dsimp only
  have source := assignment_language_iff c preset
  dsimp only at source
  rw [source]
  exact transfer c c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c)
    (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) system

end SP1Clean.Export.BootSnapshotRelease

namespace SP1Clean.Export.BootReaderRelease
open Circuit FormalModel Machine BootExecution CleanArkLib
local instance : DecidableEq (ZMod SP1Prime) := fun a b => FiniteField.instDecidableEq a b

/-- Compile both local reader predicates and both outgoing ledgers at the public boot capacities. -/
abbrev releaseCircuit (c : BootClaim) :=
  circuit c (hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c))
    (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true)

/-- Bounded boot execution is equivalent to one satisfying matrix witness whose decoded input
checks 123 remaining local table predicates and 68 channel balances, with every occurrence bound. -/
theorem r1cs_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (system : AssertionR1CS (releaseCircuit c)) :
    let pub := fun _ : Fin 0 => (0 : ZMod SP1Prime)
    c.Language ↔ ∃ wit : Fin (system.signals - 1) → ZMod SP1Prime,
      Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes) (k := BootProviders.releaseHintWords c)
        (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) (system.readInput pub wit) ∧
        CleanArkLib.check system.rows pub wit = true := by
  dsimp only
  exact (assignment_language_iff c preset).trans
    (system.private_language_with_iff _ (fun value _ => assumptions c _ _ _ _ value))

end SP1Clean.Export.BootReaderRelease

namespace SP1Clean.Export.BootTableRelease
open Circuit FormalModel Machine BootExecution BootTableRows CleanArkLib
local instance : DecidableEq (ZMod SP1Prime) := fun a b => FiniteField.instDecidableEq a b

/-- The public claim fixes one arithmetic setup for the readers, providers and all 56 instruction, control and lookup-provider families. -/
abbrev releaseCircuit (c : BootClaim) :=
  circuit c (hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c))
    (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) (releaseCapacity c)

/-- The matrix and the native opening share the private fields decoded from one ArkLib
witness. The opening checks 67 local predicates, 68 balances and all 70 occurrence bounds. -/
theorem r1cs_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (system : AssertionR1CS (releaseCircuit c)) :
    let pub := fun _ : Fin 0 => (0 : ZMod SP1Prime)
    c.Language ↔ ∃ wit : Fin (system.signals - 1) → ZMod SP1Prime,
      Opens c (n := c.limits.liveHints) (b := c.limits.liveHintBytes) (k := BootProviders.releaseHintWords c)
        (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) (releaseCapacity c) (system.readInput pub wit) ∧
        CleanArkLib.check system.rows pub wit = true := by
  dsimp only
  exact (assignment_language_iff c preset).trans
    (system.private_language_with_iff _ (fun value _ => assumptions c _ _ _ _ _ value))

private abbrev Fp := ZMod SP1Prime
variable {n b k : Nat} {c : BootClaim} {r : BootProviders.RamCapacity} {regs rows : Nat} {capacity : Family → Nat}

/-- Verify a single submitted native opening and the actual private ArkLib coordinates.
Public allocations determine the size of the private witness. -/
def checkWitness (system : AssertionR1CS (circuit c (hintCapacity n b k) r regs rows capacity))
    (s : BootProviders.Submission c n b k r) (wit : Fin (system.signals - 1) → Fp) : Bool :=
  let pub := fun _ : Fin 0 => (0 : Fp)
  system.checkWith pub wit (assumptions c _ r regs rows capacity _) (checkOpening c r regs rows capacity s)

/-- Acceptance binds the native opening to the decoded fields of this same matrix witness. -/
theorem checkWitness_iff (system : AssertionR1CS (circuit c (hintCapacity n b k) r regs rows capacity))
    (s : BootProviders.Submission c n b k r) (wit : Fin (system.signals - 1) → Fp) :
    let pub := fun _ : Fin 0 => (0 : Fp)
    checkWitness system s wit = true ↔ CleanArkLib.check system.rows pub wit = true ∧
      input? c r regs rows capacity s = some (system.readInput pub wit) ∧
      BootProviders.AcceptsWith c r s.opening s.bank (residualRows c s.opening) := by
  exact system.checkWith_iff _ wit (assumptions c _ r regs rows capacity _) (checkOpening c r regs rows capacity s)
    (checkOpening_iff c r regs rows capacity s _)

/-- Existence of an executable verifier acceptance at the release capacities
is equivalent to the bounded boot language. -/
theorem checkWitness_language_iff (c : BootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (system : AssertionR1CS (releaseCircuit c)) :
    c.Language ↔ ∃ s wit, checkWitness system s wit = true := by
  refine (r1cs_language_iff c preset system).trans ?_
  constructor
  · rintro ⟨wit,⟨s,packed,other⟩,valid⟩
    exact ⟨s,wit,(checkWitness_iff system s wit).mpr ⟨valid,packed,other⟩⟩
  · rintro ⟨s,wit,accepted⟩
    obtain ⟨valid,packed,other⟩ := (checkWitness_iff system s wit).mp accepted
    exact ⟨wit,⟨s,packed,other⟩,valid⟩

/-- For a public ELF file, the checked ArkLib matrices and native opening use the
decoded boot claim. Failure to load the file rules out every accepting witness. -/
theorem elf_checkWitness_language_iff (c : ElfBootClaim) (preset : c.limits.LE InstalledAssembly.fixedProviderPreset)
    (system : (b : BootClaim) → c.resolve? = some b → AssertionR1CS (releaseCircuit b)) :
    c.Language ↔ ∃ (b : BootClaim) (h : c.resolve? = some b), ∃ s wit, checkWitness (system b h) s wit = true := by
  rw [c.language_iff_resolve]
  have equiv (b : BootClaim) (h : c.resolve? = some b) :
      b.Language ↔ ∃ s wit, checkWitness (system b h) s wit = true := by
    obtain ⟨image,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact checkWitness_language_iff _ preset _
  exact exists_congr fun b => ⟨fun ⟨h,run⟩ => ⟨h,(equiv b h).mp run⟩,
    fun ⟨h,accepted⟩ => ⟨h,(equiv b h).mpr accepted⟩⟩

end SP1Clean.Export.BootTableRelease
