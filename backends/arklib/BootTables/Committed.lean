/-
Authors: Devon Tuma
-/
module

public import BootTables.Channels
public import BootTables.FieldReads
public import BootTables.Opening
public import CleanArkLib.CommittedChannels

/-! # Commit, challenge and disclose one SP1 boot assignment

For a fixed public installation the claimed execution must use the private
suffix of the very message that passed opening verification. The experiment
allows the prover to choose how to open after seeing the challenge. Binding
is charged to the indicated replay adversary. The reference scheme simply
discloses the complete vector, with no binding loss and no privacy.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Committed
open Air.Flat Semantics Machine FormalModel Soundness BootExecution
open SP1Clean.Export.BootTables.Channels
open NativeShard.SpatialReads.Payload CleanArkLib OracleComp
open scoped ENNReal
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

variable (layout : Packed.Policy) (c : BootClaim)

abbrev Message := EditWitness c (layout c)
abbrev Challenge (rounds : Nat) := Fin rounds → Fin (dimension c (layout c)) → SP1Field

/-- The sampled challenges are independent between rounds. The coefficients
inside a round may be reused by all channels. -/
scoped instance : SampleableType SP1Field := inferInstanceAs (SampleableType (Fin SP1Prime))

scoped instance (c : BootClaim) (l : Layout) : DecidableEq (EditWitness c l) := Opening.same c l

def localOK (w : Message layout c) : Prop := Channels.check w = true

/-- The opening must satisfy the exact relation, even when a malformed row
would decode to an executing tape. The only private input to the execution
predicate comes from the fixed PolyFun program's reads of the opened tape. -/
def target (elf : ElfBootClaim) (w : Message layout c) : Prop :=
  Public.Satisfies layout c w ∧ elf.Executes (FieldReads.readSuffix layout (some c) w)

/-- A bad ELF has no installation. On a successful load the exact source
recovers the original table assignment and hence this file's execution. -/
theorem realizes (elf : ElfBootClaim) (loaded : elf.resolve? = some c)
    (w : Message layout c) (good : (source c (layout c)).Valid (localOK layout c) w) :
    target layout c elf w := by
  have transfer : ∀ v, Public.accepts layout elf.resolve? v →
      elf.Executes (FieldReads.readSuffix layout elf.resolve? v) :=
    FieldReads.readSuffix_sound layout elf
  rw [loaded] at transfer
  have valid := (valid_iff layout c w).mp good
  exact ⟨valid, transfer w valid⟩

/-- Smaller policies need only the public guards and a successful compilation.
The measurement and the signed inputs are derived from the same opening. -/
theorem compiled (elf : ElfBootClaim) (loaded : elf.resolve? = some c)
    (preset : c.limits.LE InstalledAssembly.fixedProviderPreset) (safe : (layout c).Safe c)
    (hs : List Bytes) (w : Message layout c) (made : Packed.compile? layout hs (some c) = some w) :
    FieldReads.readSuffix layout (some c) w = hs ∧ (source c (layout c)).Valid (localOK layout c) w := by
  have transfer : ∀ v, Packed.compile? layout hs elf.resolve? = some v →
      FieldReads.readSuffix layout elf.resolve? v = hs ∧ Packed.accepts layout elf.resolve? v := by
    intro v made
    rw [FieldReads.readSuffix_eq]
    exact Packed.compiled layout elf hs v made
  rw [loaded] at transfer
  obtain ⟨same, valid⟩ := transfer w made
  exact ⟨same, (valid_iff layout c w).mpr ((Public.satisfies_iff layout c w).mpr ⟨preset, safe, valid⟩)⟩

private theorem budget (elf : ElfBootClaim) (loaded : elf.resolve? = some c)
    (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset) :
    c.limits.LE InstalledAssembly.fixedProviderPreset := by
  obtain ⟨image, _, rfl⟩ := Option.map_eq_some_iff.mp loaded
  exact preset

/-- At the original preset the public compiler works for every executing tape,
without a capacity assumption on the private trace. -/
theorem complete (elf : ElfBootClaim) (loaded : elf.resolve? = some c)
    (preset : elf.limits.LE InstalledAssembly.fixedProviderPreset)
    (hs : List Bytes) (run : elf.Executes hs) :
    ∃ w : Message releaseLayout c, Packed.compile? releaseLayout hs (some c) = some w ∧
      FieldReads.readSuffix releaseLayout (some c) w = hs ∧
      (source c (releaseLayout c)).Valid (localOK releaseLayout c) w := by
  have made := (Packed.compile?_release_iff elf preset hs).mpr run
  rw [loaded] at made
  obtain ⟨w, built⟩ := Option.isSome_iff_exists.mp made
  have limit := budget c elf loaded preset
  exact ⟨w, built, compiled releaseLayout c elf loaded limit (releaseLayout_safe c limit) hs w built⟩

/-- Executable scan. The commitment opening is verified separately by the game. -/
def verify {rounds : Nat} (w : Message layout c) (rs : Challenge layout c rounds) : Bool :=
  (source c (layout c)).check (enumerate c (layout c)) Channels.check w rs

theorem verify_iff {rounds : Nat} (w : Message layout c) (rs : Challenge layout c rounds) :
    verify layout c w rs = true ↔ (source c (layout c)).Passes (localOK layout c) w rs :=
  ChannelSource.check_iff _ _ _ _ (fun _ => Iff.rfl) _ _

theorem verify_honest {rounds : Nat} {w : Message layout c}
    (good : (source c (layout c)).Valid (localOK layout c) w) (rs : Challenge layout c rounds) :
    verify layout c w rs = true :=
  (verify_iff ..).mpr (ChannelSource.passes_of_valid _ good _)

private theorem passes_eq (rounds : Nat) :
    (fun w (rs : Challenge layout c rounds) => verify layout c w rs = true) =
      (source c (layout c)).Passes (localOK layout c) :=
  funext fun w => funext fun rs => propext (verify_iff layout c w rs)

variable {PP C D S : Type} (cs : CommitmentScheme PP (Message layout c) C D) (rounds : Nat)

/-- Even on a smaller layout every successfully compiled in-budget execution
opens honestly for all challenges. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (w : Message layout c)
    (good : (source c (layout c)).Valid (localOK layout c) w) :
    let draw := $ᵗ (Challenge layout c rounds)
    let h := CommittedCheck.honest cs w
    Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
      o.verified = true ∧ o.message = w ∧ verify layout c o.message o.challenge = true] = 1 :=
  CommittedCheck.honest_perfectCompleteness cs _ correct w
    (fun m rs => verify layout c m rs = true) (verify_honest layout c good)

/-- The binding loss belongs to the same prover and public draw as this
experiment. No assumption on its choice of opening is needed. -/
theorem falseAcceptance_le (elf : ElfBootClaim) (loaded : elf.resolve? = some c)
    (a : CommittedCheck.Prover PP (Message layout c) C D S (Challenge layout c rounds)) :
    let draw := $ᵗ (Challenge layout c rounds)
    let p := CommittedCheck.falseAcceptance cs a draw (target layout c elf)
      (fun m rs => verify layout c m rs = true)
    p.toReal ≤ (((degreeBound c (layout c) : ℝ≥0∞) / SP1Prime) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  intro draw p
  unfold p
  rw [passes_eq]
  simpa only [show Fintype.card SP1Field = SP1Prime from ZMod.card SP1Prime] using
    CommittedChannels.falseAcceptance_le (source c (layout c)) _ cs rounds _ (degree_le c (layout c))
      _ (realizes layout c elf loaded) a

/-- Full disclosure fixes the message before the challenge. For a large
layout the degree ratio may exceed one, giving a vacuous upper bound. -/
theorem disclose_falseAcceptance (elf : ElfBootClaim) (loaded : elf.resolve? = some c)
    (a : CommittedCheck.Prover Unit (Message layout c) (Message layout c) Unit S (Challenge layout c rounds)) :
    let draw := $ᵗ (Challenge layout c rounds)
    CommittedCheck.falseAcceptance (CommittedCheck.disclose (Message layout c)) a draw
      (target layout c elf) (fun m rs => verify layout c m rs = true) ≤
        ((degreeBound c (layout c) : ℝ≥0∞) / SP1Prime) ^ rounds := by
  intro draw
  rw [passes_eq]
  simpa only [show Fintype.card SP1Field = SP1Prime from ZMod.card SP1Prime] using
    CommittedChannels.disclose_falseAcceptance (source c (layout c)) _ rounds _ (degree_le c (layout c))
      _ (realizes layout c elf loaded) a

end SP1Clean.Export.BootTables.Committed
