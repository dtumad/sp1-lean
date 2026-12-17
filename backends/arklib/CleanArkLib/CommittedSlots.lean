module

public import CleanArkLib.ChannelBalance
public import CleanArkLib.Slots
public import CleanArkLib.CommittedCheck
public import ToClean.Air.SlotChannelScan

/-! # Committed openings of a public-capacity Clean ensemble

The public statement fixes the ensemble, capacities and header. The committed message
is the entire physical assignment, including the occupancy flags. Each round supplies
one fresh vector to all installed channels. The response may choose every private
prefix after seeing every challenge. The verifier checks the header and local rows
once and runs the compiled channel registry for every round.
-/

@[expose] public section

open Clean

namespace CleanArkLib.CommittedSlots
open Air.Flat Air.Flat.SlotEnsemble Air.Flat.LogUpCircuit OracleComp
open scoped ENNReal

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
variable (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)

/-- Maximum degree paid by any one installed channel at these public capacities. -/
def degreeBound := channelMaximum ens (fun ch => (channelSlots ens caps ch).length - 1)

/-- A verifier-owned header equals the leading fields of the opened assignment. -/
def OpensHeader (pub : P F) (cells : Vector F (width ens caps)) : Prop :=
  header P (.fromArray cells.toArray (.empty F)) = pub

/-- Exact native acceptance with the statement's public header. -/
def Valid [ComputableRingChar F] (pub : P F) (cells : Vector F (width ens caps)) : Prop :=
  OpensHeader ens caps pub cells ∧ Accepts ens caps cells

/-- A response passes if its opening has the claimed header and satisfies the row
assertion and each compiled round on these same cells and public challenges. -/
def Passes (pub : P F) {rounds : Nat} (cells : Vector F (width ens caps))
    (rs : Fin rounds → Fin (challengeWidth ens) → F) : Prop :=
  OpensHeader ens caps pub cells ∧ (FormalAssertion.all (rowAssertions ens caps)).Spec cells ∧
    ∀ i, ∃ t, (roundScan ens caps).Spec ((Vector.ofFn (rs i), cells), t)

variable [ComputableRingChar F] (setup : (circuit? ens caps).isSome = true) (pub : P F)
include setup

/-- At a valid challenge setup, the committed relation is precisely the public
ArkLib table system on the opened fields. -/
theorem valid_iff_system (cells : Vector F (width ens caps)) :
    Valid ens caps pub cells ↔ (TableSystem.Slots.system ens).satisfies caps pub () cells := by
  obtain ⟨free, bounded, _⟩ := (circuit?_isSome_iff ens caps).mp setup
  exact (TableSystem.Slots.satisfies_iff ens caps free bounded pub cells).symm

/-- The checked language is native witness acceptance on precisely the table
rows selected by the opening, with the public header supplied by the caller. -/
theorem valid_iff_native (cells : Vector F (width ens caps)) :
    let env := Environment.fromArray cells.toArray (.empty F)
    let free := ((circuit?_isSome_iff ens caps).mp setup).1
    Valid ens caps pub cells ↔ OpensHeader ens caps pub cells ∧
      (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      ∃ w, WitnessGeneration.assembleCells? ens pub (rows ens caps env) = some w ∧
        (EnsembleCheck.ofLookupFree free).checkWitness w = true := by
  intro env free
  apply and_congr_right
  intro same
  rw [← (show header P env = pub from same)]
  exact accepts_iff ens free caps cells

/-- Native accepted cells admit a private prefix opening at every challenge. -/
theorem passes_of_valid {cells : Vector F (width ens caps)} (good : Valid ens caps pub cells)
    {rounds : Nat} (rs : Fin rounds → Fin (challengeWidth ens) → F) :
    Passes ens caps pub cells rs := by
  obtain ⟨row, channels⟩ := (accepts_iff_polynomials ens caps setup cells).mp good.2
  refine ⟨good.1, row, fun i => (roundScan_iff ens caps cells (rs i)).mpr (fun ch => ?_)⟩
  rw [channels, map_zero]

variable [Fintype F] [SampleableType F]

/-- One unbalanced channel already bounds acceptance of the whole registry. Its
polynomial remains nonzero when its variables are included in the shared challenge. -/
theorem fixed_falseAcceptance {cells : Vector F (width ens caps)} (bad : ¬ Valid ens caps pub cells)
    (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)}[Passes ens caps pub cells rs] ≤
      ((degreeBound ens caps : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  classical
  by_cases localChecks : OpensHeader ens caps pub cells ∧ (FormalAssertion.all (rowAssertions ens caps)).Spec cells
  · have broken : ¬ ∀ ch : {c // c ∈ ens.channels}, Fingerprint.polynomial (channelInput ens caps ch cells) = 0 :=
      fun h => bad ⟨localChecks.1, (accepts_iff_polynomials ens caps setup cells).mpr ⟨localChecks.2, h⟩⟩
    obtain ⟨ch, nonzero⟩ := not_forall.mp broken
    refine (prEvent_mono _ _ _ ?_).trans (repeatedChannelBound
      (challengeIndex ens ch) (Fin.castLE_injective _) nonzero
      (le_channelMaximum ens (fun c => (channelSlots ens caps c).length - 1) ch) rounds)
    intro rs passes i
    exact (roundScan_iff ens caps cells (rs i)).mp (passes.2.2 i) ch
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => localChecks ⟨h.1, h.2.1⟩)).le.trans zero_le

variable {PP C D S : Type} (cs : CommitmentScheme PP (Vector F (width ens caps)) C D) (rounds : Nat)

/-- Soundness for arbitrary interactive provers including adaptive, randomized
openings. The binding adversary replays only the continuation from the first message. -/
theorem falseAcceptance_sq_le (a : CommittedCheck.Prover PP (Vector F (width ens caps)) C D S
    (Fin rounds → Fin (challengeWidth ens) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let p := CommittedCheck.falseAcceptance cs a draw (Valid ens caps pub) (Passes ens caps pub)
    p ^ 2 ≤ cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw) +
      p * ((degreeBound ens caps : ℝ≥0∞) / Fintype.card F) ^ rounds :=
  CommittedCheck.falseAcceptance_sq_le cs a _ _ _ (fun _ bad => fixed_falseAcceptance ens caps setup pub bad rounds)

/-- The fixed-channel error and the binding loss in ordinary real probabilities. -/
theorem falseAcceptance_le (a : CommittedCheck.Prover PP (Vector F (width ens caps)) C D S
    (Fin rounds → Fin (challengeWidth ens) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let p := CommittedCheck.falseAcceptance cs a draw (Valid ens caps pub) (Passes ens caps pub)
    p.toReal ≤ (((degreeBound ens caps : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal :=
  CommittedCheck.falseAcceptance_le cs a _ _ _
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by exact_mod_cast Fintype.card_ne_zero)))
    (fun _ bad => fixed_falseAcceptance ens caps setup pub bad rounds)

omit [Fintype F] in
/-- The actual honest commit/challenge/open experiment accepts native witnesses
with probability one under the scheme's perfect correctness. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (cells : Vector F (width ens caps))
    (good : Valid ens caps pub cells) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let h := CommittedCheck.honest cs cells
    Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
      o.verified = true ∧ o.message = cells ∧ Passes ens caps pub o.message o.challenge] = 1 :=
  CommittedCheck.honest_perfectCompleteness cs _ correct cells _ (passes_of_valid ens caps setup pub good)

end CleanArkLib.CommittedSlots
