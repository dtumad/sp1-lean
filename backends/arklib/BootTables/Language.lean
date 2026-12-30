/-
Authors: Devon Tuma
-/
module

public import BootTables.Interactive

/-! # Which tapes can pass the two disclosure experiments?

A prover can get an opening with a chosen property accepted with probability
strictly above the error bound if and only if that property holds on some
satisfying public table assignment. In particular the reference scan and
the interactive verifier recognize exactly the same tapes. A tape's length
in tokens determines the price of the canonical reader. A two-slot layout
can use a cheaper program if public execution rules out byte-free tapes.
These results give no time bound for finding an opening.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootTables.Practical.Setup
open Air.Flat Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload
open SP1Clean.Export.BootTables.Channels
open CleanArkLib LogUp Committed OracleComp
open scoped ENNReal ProbabilityTheory
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

variable {layout : Packed.Policy} {elf : ElfBootClaim} (s : Setup layout elf)

private theorem error_lt_one : (1 : ℝ≥0∞) / 2 ^ 128 < 1 := by
  apply ENNReal.div_lt_of_lt_mul
  rw [one_mul]
  exact one_lt_pow₀ (by norm_num) (by decide)

/-- The reference prover must both open successfully and pass all eight scans.
The property is evaluated on the message it actually opens. -/
def ReferenceAboveError (test : s.Assignment → Prop) : Prop :=
  let cs := CommittedCheck.disclose s.Assignment
  ∃ (S : Type) (a : CommittedCheck.Prover Unit s.Assignment s.Assignment Unit S (s.Coins 8)),
    1 / 2 ^ 128 < Pr{let out ← CommittedCheck.start cs a >>=
      CommittedCheck.resume cs a ($ᵗ (s.Coins 8))}[out.verified ∧ test out.message ∧
        Committed.verify layout s.claim out.message out.challenge]

/-- The combined prover may keep arbitrary private state across the opening,
the helper columns and all nine ArkLib interactions. -/
def CombinedAboveError (test : s.Assignment → Prop) : Prop :=
  ∃ (S T U : Type) (a : Combined.Opening Unit s.Assignment s.Assignment Unit S T (s.Coins 7))
    (helper : s.Assignment → T →
      (Fin ((source s.claim (layout s.claim)).arity s.byte.split.index + 1) → SP1Field) →
        ProbComp (Column SP1Field 15 × U))
    (play : s.Assignment → U → Claim SP1Field 15 → Play SP1Field 15 T),
    1 / 2 ^ 128 < Pr{let out ← s.experiment helper play (CommittedCheck.disclose s.Assignment) a}[
      out.2 ∧ test out.1]

/-- Any valid assignment can be disclosed honestly, even when the compiler
would choose a different assignment. -/
theorem reference_above_iff (test : s.Assignment → Prop) :
    s.ReferenceAboveError test ↔ ∃ w, Public.Satisfies layout s.claim w ∧ test w := by
  constructor
  · rintro ⟨S, a, wins⟩
    by_contra! no
    apply (not_le_of_gt wins)
    refine (prEvent_mono _ _ _ ?_).trans (s.reference a)
    rintro out ⟨opened, prop, passed⟩
    exact ⟨opened, fun h => no _ h.1 prop, passed⟩
  · rintro ⟨w, valid, prop⟩
    let cs := CommittedCheck.disclose s.Assignment
    have perfect := Committed.perfectCompleteness layout s.claim cs 8
      (CommittedCheck.disclose_correct _) w ((Channels.valid_iff layout s.claim w).mpr valid)
    refine ⟨Unit, CommittedCheck.honest cs w, error_lt_one.trans_le ?_⟩
    refine perfect.ge.trans (prEvent_mono _ _ _ ?_)
    rintro out ⟨opened, same, passed⟩
    exact ⟨opened, same.symm ▸ prop, passed⟩

/-- Success above the same threshold in the interactive game is equivalent
to the existence of an opening satisfying the original table constraints. -/
theorem combined_above_iff (test : s.Assignment → Prop) :
    s.CombinedAboveError test ↔ ∃ w, Public.Satisfies layout s.claim w ∧ test w := by
  constructor
  · rintro ⟨S, T, U, a, helper, play, wins⟩
    by_contra! no
    apply (not_le_of_gt wins)
    refine (prEvent_mono _ _ _ ?_).trans (s.combined helper play a)
    exact fun out h => ⟨h.1, fun good => no _ good.1 h.2⟩
  · rintro ⟨w, valid, prop⟩
    let cs := CommittedCheck.disclose s.Assignment
    have perfect := Combined.dense_perfectCompleteness (rounds := 7) cs s.byte.rest
      (localOK layout s.claim) s.byte.scan s.byte.read s.byte.room 9 s.byte.scan_iff
      (CommittedCheck.disclose_correct _) w ((BytePlan.valid_iff_system layout s.claim s.byte w).mpr valid)
    refine ⟨Unit, Unit, Unit, Combined.Opening.honest cs w,
      fun m _ r => pure ((columns s.byte.room (s.byte.read m) r).honest, ()),
      fun _ _ q => q.densePlay, error_lt_one.trans_le ?_⟩
    refine perfect.ge.trans (prEvent_mono _ _ _ ?_)
    exact fun out h => ⟨h.2, h.1.symm ▸ prop⟩

/-- For a given public installation the two games recognize the same tapes.
The event includes the actual suffix, so it distinguishes different private
executions with identical public observations. -/
theorem same_tapes (hs : List Bytes) :
    s.CombinedAboveError (fun w => s.suffix w = hs) ↔
      s.ReferenceAboveError (fun w => s.suffix w = hs) := by
  rw [s.combined_above_iff, s.reference_above_iff]

open Interactive OracleSpec Gadgets.ByteChunks in
/-- The interactive disclosure game can cross the error threshold with an exact
writer result if and only if the scan game can do so on that tape and its length
gives the claimed charge. The transcript and logs can be fixed arbitrarily. -/
theorem measured_tapes_iff {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    (tr : Transcript protocol) (lp lv : QueryLog ambient) (hs : List Bytes) (b : Nat) :
    let A := Extraction.access ambient protocol (FieldReads.source layout (some s.claim))
    let q := FieldReads.capacity layout (some s.claim)
    s.CombinedAboveError (fun w => A.runWithCost (Extraction.checkedProgram SP1Prime q)
      ⟨(), tr, w, lp, lv⟩ = (some hs, fun _ => b)) ↔
      s.ReferenceAboveError (fun w => s.suffix w = hs) ∧ b = Reader.checkedReads q (cost hs) := by
  intro A q
  rw [s.combined_above_iff, s.reference_above_iff]
  constructor
  · rintro ⟨w, valid, ran⟩
    have eq := (FieldReads.runWithCost_checked ambient protocol layout s.claim w valid tr lp lv).symm.trans
      ran
    have same : s.suffix w = hs := Option.some.inj (congrArg Prod.fst eq)
    refine ⟨⟨w, valid, same⟩, ?_⟩
    rw [← same]
    exact (congrFun (congrArg Prod.snd eq) ()).symm
  · rintro ⟨⟨w, valid, rfl⟩, rfl⟩
    exact ⟨w, valid, FieldReads.runWithCost_checked ambient protocol layout s.claim w valid tr lp lv⟩

/-- A successful compilation is enough to cross the threshold with the
specified tape. This is a sufficient condition for the smaller layout. -/
theorem above_of_compiled (hs : List Bytes) (w : s.Assignment)
    (made : Packed.compile? layout hs (some s.claim) = some w) :
    s.CombinedAboveError (fun m => s.suffix m = hs) := by
  obtain ⟨same, valid⟩ := s.compiled hs w made
  exact (s.combined_above_iff _).mpr ⟨w, (Channels.valid_iff layout s.claim w).mp valid, same⟩

/-- The extracted tape executes the file even if the strategy never uses
the compiler. An undersized installation may still miss some executions. -/
theorem executes_of_above (hs : List Bytes)
    (above : s.CombinedAboveError (fun w => s.suffix w = hs)) : elf.Executes hs := by
  obtain ⟨w, valid, rfl⟩ := (s.combined_above_iff _).mp above
  exact (Committed.realizes layout s.claim elf s.loaded w
    ((Channels.valid_iff layout s.claim w).mpr valid)).2

/-- A predicate can be required along with the execution target at the
same disclosure error precisely when every satisfying assignment meets it. -/
theorem combined_recovery_iff (P : s.Assignment → Prop) :
    (¬ s.CombinedAboveError (fun w => ¬ (target layout s.claim elf w ∧ P w))) ↔
    ∀ w, Public.Satisfies layout s.claim w → P w := by
  rw [s.combined_above_iff]
  constructor
  · intro ok w good
    exact (not_not.mp (fun fail => ok ⟨w, good, fail⟩)).2
  · rintro h ⟨w, good, bad⟩
    exact bad ⟨Committed.realizes layout s.claim elf s.loaded w
      ((Channels.valid_iff layout s.claim w).mpr good), h w good⟩

open Interactive Gadgets.ByteChunks in
/-- A successful public specialization gives one measured field read.
Every adaptive strategy has probability at most the disclosure error of
accepting without recovery of the very tape that executes the ELF. -/
theorem oneByte_extraction {ι : Type} (ambient : OracleSpec ι) (protocol : ProtocolSpec)
    {r : Reader.Program SP1Prime (layout s.claim).advice.queue}
    (found : FieldReads.oneByte? s.claim _ = some r) :
    let A := Extraction.access ambient protocol (FieldReads.source layout (some s.claim))
    A.CostAtMost (some <$> r) (fun _ => 1) ∧
      ¬ s.CombinedAboveError (fun w => ¬ (target layout s.claim elf w ∧
        Reader.run (Reader.cell (FieldReads.source layout (some s.claim) w)) r = s.suffix w ∧
        ∀ tr lp lv, A.runWithCost (some <$> r) ⟨(), tr, w, lp, lv⟩ =
          (some (s.suffix w), fun _ => 1))) := by
  intro A
  refine ⟨FieldReads.oneByte_budget ambient protocol layout found, (s.combined_recovery_iff _).mpr ?_⟩
  exact fun w good => ⟨FieldReads.run_oneByte layout s.loaded found w good,
    FieldReads.runWithCost_oneByte ambient protocol layout s.loaded found w good⟩

open PFunctor Gadgets.ByteChunks in
/-- If two different tapes can each cross the error threshold, a constant
answer cannot meet it against every prover. After successful specialization
the exact minimum is one request. Compiling both tapes is sufficient by
`above_of_compiled`. A candidate reader can use any field in the disclosure. -/
theorem oneByte_budget_iff {r : Reader.Program SP1Prime (layout s.claim).advice.queue}
    (found : FieldReads.oneByte? s.claim _ = some r)
    {xs ys : List Bytes} (distinct : xs ≠ ys)
    (left : s.CombinedAboveError (fun w => s.suffix w = xs))
    (right : s.CombinedAboveError (fun w => s.suffix w = ys)) (b : ℕ) :
    (∃ t : FreeM (monomial (Fin s.openingFields) SP1Field) (List Bytes),
      (¬ s.CombinedAboveError (fun w => ¬ (target layout s.claim elf w ∧
        Reader.run (fun i => (Opening.equiv s.claim (layout s.claim) w).get i) t = s.suffix w))) ∧
      t.IsChargeBound (fun _ => 1) b) ↔ 1 ≤ b := by
  simp only [s.combined_recovery_iff]
  refine (FieldReads.satisfying_budget_iff layout s.loaded found b).trans (or_iff_left ?_)
  rintro ⟨zs, same⟩
  obtain ⟨u, gu, hu⟩ := (s.combined_above_iff _).mp left
  obtain ⟨v, gv, hv⟩ := (s.combined_above_iff _).mp right
  exact distinct (((same u gu).trans hu).symm.trans ((same v gv).trans hv))

end SP1Clean.Export.BootTables.Practical.Setup
