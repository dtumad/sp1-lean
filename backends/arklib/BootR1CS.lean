import SP1Clean.Export.BootTableRelease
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

/-- The public claim fixes one arithmetic setup for the readers, providers and all 48 instruction and lookup-provider families. -/
abbrev releaseCircuit (c : BootClaim) :=
  circuit c (hintCapacity c.limits.liveHints c.limits.liveHintBytes (BootProviders.releaseHintWords c))
    (BootProviders.releaseCapacity c) 32 (targetReaderCapacity c.limits true) (releaseCapacity c)

/-- The matrix and the native opening share the private fields decoded from one ArkLib
witness. The opening checks 75 local predicates, 68 balances and all 70 occurrence bounds. -/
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

end SP1Clean.Export.BootTableRelease
