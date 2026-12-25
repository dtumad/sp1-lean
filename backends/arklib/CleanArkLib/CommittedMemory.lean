/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.CommittedSlots
public import CleanArkLib.Memory

/-! # A committed two-cell memory with authenticated private reads

All four slots and both public endpoints are fixed by the first message.
The ten signed State occurrences give degree nine per round over the toy
field of order seventeen. After opening, every challenged check reads the
same assignment that determines the extracted PolyFun trace.
-/

@[expose] public section

open Clean hiding Table

namespace CleanArkLib.Memory
open Air.Flat Air.Flat.MemoryExample Air.Flat.SlotEnsemble OracleComp
open scoped ENNReal

/-- Two verifier occurrences and two State messages in each physical row. -/
theorem state_count : ensemble.interactionCount state.name caps.toList = 10 := by
  change ensemble.verifierOperations.interactions.countP (·.channel.name == state.name) +
    (4 * component.operations.interactions.countP (·.channel.name == state.name) + 0) = 10
  rw [Component.interactions_eq]
  rfl

/-- Even full occupancy satisfies the natural bound for exact balance. -/
theorem setup : (circuit? ensemble caps).isSome = true := by
  refine (circuit?_isSome_iff ..).mpr ⟨free, bounded, ?_⟩
  simp only [Ensemble.interactionsFit, List.all_eq_true]
  intro ch member
  obtain rfl := List.mem_singleton.mp (show ch ∈ [state.toRaw] from member)
  change (Clean.Balance.logUp (F := F)).fits (ensemble.interactionCount state.name caps.toList) = true
  rw [state_count]
  rfl

theorem degree_eq : CommittedSlots.degreeBound ensemble caps = 9 := by
  change [0, ensemble.interactionCount state.name caps.toList - 1].max (by simp) = 9
  rw [List.max_cons_cons_nil, state_count]
  rfl

/-- One pole and three coefficients for clock and both cells. -/
abbrev Challenge (rounds : Nat) := Fin rounds → Fin (challengeWidth ensemble) → F

theorem challenge_width : challengeWidth ensemble = 4 := rfl

theorem opening_width : width ensemble caps = 33 := rfl

/-- The verifier sees the header and opening. No private trace is an input. -/
def verify (input : Header F) {rounds : Nat} (cells : Assignment) (rs : Challenge rounds) : Bool :=
  CommittedSlots.check ensemble caps input cells rs

/-- The same acceptance predicate as the Clean assertion on every opening. -/
theorem verify_iff (input : Header F) {rounds : Nat} (cells : Assignment) (rs : Challenge rounds) :
    verify input cells rs = true ↔ CommittedSlots.Passes ensemble caps input cells rs :=
  CommittedSlots.check_iff ..

/-- The actual compiler preserves the requested private trace and passes every challenge. -/
theorem encode_complete {input : Header F} {events : List Access}
    (run : Interpretation machine boundary admissible input events) :
    ∃ cells, encode? input events = some cells ∧ extract cells = events ∧
      ∀ {rounds}, ∀ rs : Challenge rounds, verify input cells rs = true := by
  obtain ⟨w, built⟩ := realizes.compiler.complete input events run
  have compiled : encode? input events = some (pack w) := congrArg (Option.map pack) built
  obtain ⟨same, sat⟩ := encoded compiled
  refine ⟨pack w, compiled, same, fun rs => (verify_iff ..).mpr ?_⟩
  exact CommittedSlots.passes_of_valid ensemble caps setup input
    ((CommittedSlots.valid_iff_system ensemble caps setup input _).mpr sat) rs

private theorem budget (ch : {c // c ∈ ensemble.channels}) :
    (channelSource ensemble caps).capacity ch - 1 ≤ 9 :=
  (CommittedSlots.channel_bound ensemble caps ch).trans_eq degree_eq

private theorem realizes_opening (input : Header F) (cells : Assignment)
    (good : (channelSource ensemble caps).Valid (fun v => checkLocal ensemble caps input v = true) cells) :
    Interpretation machine boundary admissible input (extract cells) :=
  sound ((CommittedSlots.valid_iff_system ensemble caps setup input cells).mp
    ((CommittedSlots.valid_iff_source ensemble caps setup input cells).mpr good))

private theorem passes_eq (input : Header F) (rounds : Nat) :
    (fun cells (rs : Challenge rounds) => verify input cells rs = true) =
      (channelSource ensemble caps).Passes (fun v => checkLocal ensemble caps input v = true) :=
  funext fun cells => funext fun rs => propext ((verify_iff ..).trans
    (CommittedSlots.passes_iff_source ensemble caps input cells rs))

attribute [local instance 2000] FiniteField.instDecidableEq
scoped instance : SampleableType F := inferInstanceAs (SampleableType (Fin 17))

variable {PP C D S : Type} (cs : CommitmentScheme PP Assignment C D) (rounds : Nat)

/-- A perfectly correct commitment accepts each honest encoding with probability one. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) {input : Header F} {events : List Access}
    (run : Interpretation machine boundary admissible input events) :
    ∃ cells, encode? input events = some cells ∧ extract cells = events ∧
      let draw := $ᵗ (Challenge rounds)
      let h := CommittedCheck.honest cs cells
      Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
        o.verified = true ∧ o.message = cells ∧ verify input o.message o.challenge = true] = 1 := by
  obtain ⟨cells, built, same, good⟩ := encode_complete run
  exact ⟨cells, built, same, CommittedCheck.honest_perfectCompleteness cs _ correct cells
    (fun v rs => verify input v rs = true) good⟩

/-- Even with an adaptive opening, the conclusion concerns the private reads of
the accepted message itself. The binding term uses the same prover and sampler. -/
theorem falseAcceptance_le (input : Header F)
    (a : CommittedCheck.Prover PP Assignment C D S (Challenge rounds)) :
    let draw := $ᵗ (Challenge rounds)
    let p := CommittedCheck.falseAcceptance cs a draw
      (fun cells => Interpretation machine boundary admissible input (extract cells))
      (fun cells rs => verify input cells rs = true)
    p.toReal ≤ (((9 : ℝ≥0∞) / 17) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  intro draw p
  unfold p
  rw [passes_eq]
  simpa only [show Fintype.card F = 17 from ZMod.card 17, Nat.cast_ofNat] using
    CommittedChannels.falseAcceptance_le (channelSource ensemble caps) _ cs rounds 9 budget _
      (realizes_opening input) a

/-- Revealing all thirty-three fields at commitment time removes the binding loss. -/
theorem disclose_falseAcceptance (input : Header F)
    (a : CommittedCheck.Prover Unit Assignment Assignment Unit S (Challenge rounds)) :
    let draw := $ᵗ (Challenge rounds)
    CommittedCheck.falseAcceptance (CommittedCheck.disclose Assignment) a draw
      (fun cells => Interpretation machine boundary admissible input (extract cells))
      (fun cells rs => verify input cells rs = true) ≤ ((9 : ℝ≥0∞) / 17) ^ rounds := by
  intro draw
  rw [passes_eq]
  simpa only [show Fintype.card F = 17 from ZMod.card 17, Nat.cast_ofNat] using
    CommittedChannels.disclose_falseAcceptance (channelSource ensemble caps) _ rounds 9 budget _
      (realizes_opening input) a

end CleanArkLib.Memory
