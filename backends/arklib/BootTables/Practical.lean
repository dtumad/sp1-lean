/-
Authors: Devon Tuma
-/
module

public import BootTables.BytePlan
public import BootTables.Errors
public import CleanArkLib.LogUp.Communication

/-! # A public boot installation with a checked error budget

The loader, preset, capacity tests, byte channel selection and two degree
bounds run before the message is chosen. No private input, trace height,
terminal measurements or provisional witness is used in installation.
The same installation can drive the reference scan and the combined check.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Practical
open Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload
open SP1Clean.Export.BootTables.Channels
open CleanArkLib LogUp Committed OracleComp
open scoped ENNReal ProbabilityTheory
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

/-- A successfully installed public verifier. The byte check uses a cube
with 32,768 positions and the rest has at most 5,056 sites per channel. -/
abbrev Setup (layout : Packed.Policy) (elf : ElfBootClaim) :=
  { a : (c : BootClaim) × BytePlan.Plan c (layout c) 15 //
    elf.resolve? = some a.1 ∧ GuardRead.setup a.1 (layout a.1) ∧
    degreeBound a.1 (layout a.1) ≤ 25_003 ∧ a.2.degreeBound ≤ 5_055 }

/-- A malformed ELF or an excessive public capacity fails closed. -/
def install? (layout : Packed.Policy) (elf : ElfBootClaim) : Option (Setup layout elf) :=
  match h : elf.resolve? with
  | none => none
  | some c => do
    if bounds : GuardRead.setup c (layout c) then
      let p ← BytePlan.install? c (layout c) 15
      if room : degreeBound c (layout c) ≤ 25_003 ∧ p.degreeBound ≤ 5_055 then
        return ⟨⟨c, p⟩, h, bounds, room⟩
      else none
    else none

namespace Setup

variable {layout : Packed.Policy} {elf : ElfBootClaim} (s : Setup layout elf)

def claim := s.val.1

def byte : BytePlan.Plan s.claim (layout s.claim) 15 := s.val.2

theorem loaded : elf.resolve? = some s.claim := s.property.1

theorem bounds : GuardRead.setup s.claim (layout s.claim) := s.property.2.1

include s in
/-- Resolving the ELF preserves its public limits, so the setup also supplies the
preset hypothesis of the release equivalence. -/
theorem preset : elf.limits.LE InstalledAssembly.fixedProviderPreset := by
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp s.loaded
  have limits := s.bounds.1
  rw [← same] at limits
  exact limits

theorem full : degreeBound s.claim (layout s.claim) ≤ 25_003 := s.property.2.2.1

theorem other : s.byte.degreeBound ≤ 5_055 := s.property.2.2.2

/-- An abstract setup is returned by the public installer exactly when its byte
partition is the one selected from the actual channel registry. The loader and
the capacity tests already follow from the setup's data. -/
theorem install?_eq_some_iff :
    Practical.install? layout elf = some s ↔
      BytePlan.install? s.claim (layout s.claim) 15 = some s.byte := by
  obtain ⟨⟨c, plan⟩, loaded, bounds, room⟩ := s
  change _ ↔ BytePlan.install? c (layout c) 15 = some plan
  unfold Practical.install?
  split
  · rename_i failed
    rw [loaded] at failed
    contradiction
  · rename_i c' resolved
    have same : c' = c := Option.some.inj (resolved.symm.trans loaded)
    subst c'
    rw [dif_pos bounds]
    cases selected : BytePlan.install? c (layout c) 15 with
    | none => simp
    | some chosen =>
      by_cases fits : degreeBound c (layout c) ≤ 25_003 ∧ chosen.degreeBound ≤ 5_055
      · simp [fits]
      · have different : chosen ≠ plan := fun eq => fits (eq ▸ room)
        simp [fits, different]

abbrev Assignment := Committed.Message layout s.claim

abbrev Coins (rounds : Nat) := Challenge layout s.claim rounds

/-- The full disclosure game transmits this many fields at commitment time
and checks equality with a second copy at response time. -/
def openingFields := Opening.width s.claim (layout s.claim)

/-- The combined prover also supplies nine complete auxiliary columns and
fifteen round polynomials per column. Decommitment is unit for disclosure. -/
def responseFields := s.openingFields + 9 * Combined.proofWidth 15

/-- Seven scan vectors followed by nine independent interactive transcripts. -/
def challengeFields :=
  7 * dimension s.claim (layout s.claim) + 9 * Combined.tapeWidth 4 15

/-- The recorded tuple arity determines the actual tape width. -/
theorem tape_width :
    Combined.tapeWidth ((source s.claim (layout s.claim)).arity s.byte.split.index) 15 = 36 := by
  rw [s.byte.width]
  rfl

/-- A fixed program reads only the source tape of the submitted assignment. -/
def suffix (w : s.Assignment) := FieldReads.readSuffix layout (some s.claim) w

/-- The smaller layout accepts every compiler output it can fit. The public
installation supplies all side conditions about the preset and layout. -/
theorem compiled (hs : List Bytes) (w : s.Assignment)
    (made : Packed.compile? layout hs (some s.claim) = some w) :
    s.suffix w = hs ∧
      (source s.claim (layout s.claim)).Valid (localOK layout s.claim) w :=
  Committed.compiled layout s.claim elf s.loaded s.bounds.1 s.bounds.2.1 hs w made

/-- Pointwise completeness of both deterministic replays. No nonzero
denominator condition or assumption about random coins occurs here. -/
theorem replays (hs : List Bytes) (w : s.Assignment)
    (made : Packed.compile? layout hs (some s.claim) = some w)
    (rs : s.Coins 8) (scan : s.Coins 7) (tapes : Fin 9 → s.byte.Tape) :
    s.suffix w = hs ∧ Committed.verify layout s.claim w rs = true ∧
      s.byte.verify w w scan tapes (fun i => s.byte.prove w (tapes i)) = true := by
  obtain ⟨same, valid⟩ := s.compiled hs w made
  exact ⟨same, Committed.verify_honest _ _ valid rs, s.byte.verify_honest valid scan tapes⟩

variable {PP C D S T U : Type}

/-- For any commitment, the binding loss comes from the named replay prover. -/
theorem reference_le (cs : CommitmentScheme PP s.Assignment C D)
    (a : CommittedCheck.Prover PP s.Assignment C D S (s.Coins 8)) :
    let draw := $ᵗ (s.Coins 8)
    let p := CommittedCheck.falseAcceptance cs a draw (target layout s.claim elf)
      (fun m rs => Committed.verify layout s.claim m rs = true)
    p.toReal ≤ 1 / 2 ^ 128 +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  have bound := Errors.reference_real s.full
  rw [show Fintype.card SP1Field = SP1Prime from ZMod.card SP1Prime] at bound
  exact (Committed.falseAcceptance_le layout s.claim cs 8 elf s.loaded a).trans
    (add_le_add_left bound _)

/-- Either the opened assignment is invalid or its own suffix fails to
execute the ELF. The probability of accepting either failure is bounded. -/
theorem reference (a : CommittedCheck.Prover Unit s.Assignment s.Assignment Unit S (s.Coins 8)) :
    CommittedCheck.falseAcceptance (CommittedCheck.disclose s.Assignment) a ($ᵗ (s.Coins 8))
      (target layout s.claim elf) (fun m rs => Committed.verify layout s.claim m rs = true) ≤
      1 / 2 ^ 128 := by
  have bound := Errors.reference s.full
  rw [show Fintype.card SP1Field = SP1Prime from ZMod.card SP1Prime] at bound
  exact (Committed.disclose_falseAcceptance layout s.claim 8 elf s.loaded a).trans bound

/-- Portability boundary for other Sumcheck implementations. The continuation
may keep arbitrary private state but must satisfy the false-statement bound
for every claim the preceding interaction can create. -/
theorem combined_of_sumcheck
    (a : Combined.Opening Unit s.Assignment s.Assignment Unit S T (s.Coins 7))
    (stage : s.Assignment → Stage SP1Field ((source s.claim (layout s.claim)).arity s.byte.split.index) 15 T U)
    (bound : ∀ m u q, ¬ q.Valid → Pr{let out ← (stage m).finish u q}[out.1] ≤
      ((5 * 15 : ℕ) : ℝ≥0∞) / Fintype.card SP1Field) :
    Pr{let out ← Combined.run (CommittedCheck.disclose s.Assignment) a s.byte.scan s.byte.read s.byte.room stage 9}[
      out.2 ∧ ¬ target layout s.claim elf out.1] ≤ 1 / 2 ^ 128 :=
  (Combined.disclose_falseAcceptance s.byte.rest (localOK layout s.claim) s.byte.scan s.byte.read
    s.byte.room stage 9 s.byte.scan_iff _ (BytePlan.realizes layout s.claim s.byte elf s.loaded)
    bound _ s.byte.degree_le a).trans (Errors.combined s.other s.byte.room)

end Setup
end SP1Clean.Export.BootTables.Practical
