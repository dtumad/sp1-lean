module

public import CleanArkLib.CommittedChannels
public import CleanArkLib.Slots
public import ToClean.Air.SlotChannelSource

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
def degreeBound := channelMaximum ens (fun ch => ens.interactionCount ch.name caps.toList - 1)

theorem channel_bound (ch : {c // c ∈ ens.channels}) :
    (channelSource ens caps).capacity ch - 1 ≤ degreeBound ens caps := by
  change (channelSlots ens caps ch.val).length - 1 ≤ _
  rw [channelSlots_length]
  exact le_channelMaximum ens (fun c => ens.interactionCount c.name caps.toList - 1) ch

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

/-- Directly evaluate the prefix recurrences. No response fields need to be sent. -/
def check (pub : P F) {rounds : Nat} (cells : Vector F (width ens caps))
    (rs : Fin rounds → Fin (challengeWidth ens) → F) : Bool :=
  (channelSource ens caps).check ⟨ens.channels.attach, List.mem_attach _⟩
    (checkLocal ens caps pub) cells rs

theorem passes_iff_source (pub : P F) {rounds : Nat} (cells : Vector F (width ens caps))
    (rs : Fin rounds → Fin (challengeWidth ens) → F) :
    Passes ens caps pub cells rs ↔
      (channelSource ens caps).Passes (fun v => checkLocal ens caps pub v = true) cells rs :=
  (channelSource_passes_iff ens caps pub cells rs).symm

/-- The executable checker accepts exactly the assignments admitting a prefix opening. -/
theorem check_iff (pub : P F) {rounds : Nat} (cells : Vector F (width ens caps))
    (rs : Fin rounds → Fin (challengeWidth ens) → F) :
    check ens caps pub cells rs = true ↔ Passes ens caps pub cells rs := by
  rw [check, passes_iff_source]
  exact ChannelSource.check_iff _ _ _ _ (fun _ => Iff.rfl) cells rs

variable [ComputableRingChar F] (setup : (circuit? ens caps).isSome = true) (pub : P F)
include setup

theorem valid_iff_source (cells : Vector F (width ens caps)) :
    Valid ens caps pub cells ↔
      (channelSource ens caps).Valid (fun v => checkLocal ens caps pub v = true) cells :=
  (channelSource_valid_iff ens caps setup pub cells).symm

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
  rw [passes_iff_source]
  exact ChannelSource.passes_of_valid _ ((valid_iff_source ens caps setup pub _).mp good) rs

variable [Fintype F] [SampleableType F]

/-- One unbalanced channel already bounds acceptance of the whole registry. Its
polynomial remains nonzero when its variables are included in the shared challenge. -/
theorem fixed_falseAcceptance {cells : Vector F (width ens caps)} (bad : ¬ Valid ens caps pub cells)
    (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)}[Passes ens caps pub cells rs] ≤
      ((degreeBound ens caps : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  have h := CommittedChannels.fixed_falseAcceptance (channelSource ens caps)
    (fun v => checkLocal ens caps pub v = true) rounds (degreeBound ens caps) (channel_bound ens caps)
    (mt (valid_iff_source ens caps setup pub cells).mpr bad)
  exact (prEvent_mono _ _ _ fun rs pass => (passes_iff_source ens caps pub cells rs).mp pass).trans h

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
