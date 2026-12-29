module

public import CleanArkLib.CommittedChannels
public import CleanArkLib.Table
public import ToClean.Air.TableChannelSource

/-! # Commit, challenge and open for exact-height tables

The ensemble, height vector and header are public before the commitment. Opening
reveals the entire row assignment. The verifier checks local constraints exactly,
including fixed columns and finite lookups. Only channel balance is randomized.
Each round uses a shared challenge and Clean's prefix assertion on every channel.
-/

@[expose] public section

open Clean

namespace CleanArkLib.CommittedTables
open Air.Flat EnsembleWiring LogUpCircuit OracleComp
open scoped ENNReal

/-- One message contains every physical row, in table order. -/
abbrev Rows (F : Type) := List (List (Array F))

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
  {ens : Ensemble F P} (d : EnsembleCheck ens) (hs : Vector Nat ens.tables.length) (header : P F)

/-- Select all physical occurrences, before evaluating their weights. -/
def occurrences (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) (ch : RawChannel F) :=
  (ledger ens hs).filter fun i => i.channel.name == ch.name

/-- The largest channel degree is determined entirely by public data. -/
def degreeBound (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) :=
  channelMaximum ens fun ch => ens.interactionCount ch.name hs.toList - 1

theorem channel_bound (ch : {c // c ∈ ens.channels}) :
    (channelSource ens hs header).capacity ch - 1 ≤ degreeBound ens hs := by
  change ((ledger ens hs).filter (·.channel.name == ch.val.name)).length - 1 ≤ _
  rw [ledger_count]
  exact le_channelMaximum ens (fun c => ens.interactionCount c.name hs.toList - 1) ch

private theorem inputs_eq (ch : {c // c ∈ ens.channels}) (rows : Rows F) :
    TableSystem.inputs (occurrences ens hs ch.val) (channel_shape ens hs ch) (pack header rows) =
      (channelSource ens hs header).read ch rows :=
  TableSystem.inputs_eq _ _ (width := (pack header rows).size) ⟨_, rfl⟩

private theorem checked_rows (w : EnsembleWitness ens) :
    w.tables.all d.checkTable = true ↔
      List.Forall₂ (fun c rs => ∀ r ∈ rs, TableSystem.Row d.lookups c r)
        ens.tables (w.tables.map Table.table) := by
  rw [← w.tables_map_component, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same, List.all_eq_true]
  refine forall₂_congr fun t ht => ?_
  have member := EnsembleWitness.component_mem_tables_of_mem ht
  rw [d.checkTable_iff member]
  exact forall₂_congr fun r _ => ((TableSystem.row_iff d t.component r).trans
    (RowConstraints.row_iff d t.component member ⟨r, rfl⟩ t.data)).symm

variable [ComputableRingChar F]

/-- Deterministic truth is the exact ArkLib relation on the opened cells. -/
def Valid (rows : Rows F) : Prop := (TableSystem.system d).satisfies hs header () rows

/-- Prefixes may depend on all challenges. Every scan reads the same committed rows. -/
def Passes {rounds : Nat} (rows : Rows F) (rs : Fin rounds → Fin (challengeWidth ens) → F) : Prop :=
  TableSystem.Local d hs header rows ∧ ∀ ch : {c // c ∈ ens.channels},
    let xs := occurrences ens hs ch.val
    ∃ shape : ∀ i ∈ xs, i.channel.arity = ch.val.arity, ∀ j,
      ∃ t, (Fingerprint.circuit (F := F) ch.val.arity xs.length).Spec
        (Vector.ofFn (rs j ∘ challengeIndex ens ch), TableSystem.inputs xs shape (pack header rows), t)

/-- The executable source reads the same signed field vectors as the table polynomials. -/
theorem valid_iff_source (rows : Rows F) :
    Valid d hs header rows ↔ (channelSource ens hs header).Valid (TableSystem.Local d hs header) rows := by
  change TableSystem.Satisfies d hs header rows ↔ _
  rw [TableSystem.Satisfies, ChannelSource.Valid]
  refine and_congr_right fun _ => ?_
  rw [Subtype.forall]
  refine forall₂_congr fun c mem => ?_
  let ch : {c // c ∈ ens.channels} := ⟨c, mem⟩
  rw [← Fingerprint.polynomial_eq_zero_iff, ← inputs_eq hs header ch rows]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨channel_shape ens hs ch, h⟩⟩

theorem passes_iff_source {rounds : Nat} (rows : Rows F) (rs : Fin rounds → Fin (challengeWidth ens) → F) :
    Passes d hs header rows rs ↔
      (channelSource ens hs header).Passes (TableSystem.Local d hs header) rows rs := by
  rw [Passes, ChannelSource.passes_iff_prefixes]
  refine and_congr_right fun _ => forall_congr' fun ch => ?_
  rw [← inputs_eq hs header ch rows]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨channel_shape ens hs ch, h⟩⟩

/-- Reconstruct the installed shapes and check rows and lookups. Channel balance
is checked exclusively by the challenge scans on the same arrays. -/
def checkLocal (rows : Rows F) : Bool :=
  (WitnessGeneration.assembleCells? ens header rows).any fun w =>
    heights w == hs && (ens.interactionCounts hs.toList).all (fun p => (Balance.logUp (F := F)).fits p.2) &&
      w.tables.all d.checkTable

theorem checkLocal_iff (rows : Rows F) :
    checkLocal d hs header rows = true ↔ TableSystem.Local d hs header rows := by
  have fit := WitnessGeneration.assembleCells?_isSome_iff ens header rows
  unfold checkLocal
  cases built : WitnessGeneration.assembleCells? ens header rows with
  | none =>
    rw [built] at fit
    have no : ¬ List.Forall₂ WitnessGeneration.Fits ens.tables rows := by simpa using fit.symm
    simp only [TableSystem.Local, TableSystem.fixed_iff]
    exact ⟨nofun, fun ok => False.elim (no ok.1)⟩
  | some w =>
    obtain ⟨rfl, rfl⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    have fits := fit.mp (by rw [built]; rfl)
    have lengths : (w.tables.map Table.table).map List.length = (heights w).toList := by
      simp [heights, EnsembleWitness.heights, List.map_map, Function.comp_def]
    simp only [Option.any_some, Ensemble.interactionCounts_fit, Bool.and_eq_true, beq_iff_eq, checked_rows, TableSystem.Local,
      lengths, Vector.toList_inj, TableSystem.fixed_iff, pack_witness, and_assoc]
    constructor
    · rintro ⟨rfl, counts, valid⟩
      exact ⟨fits, rfl, counts, valid, assignment_size w⟩
    · exact fun ok => ⟨ok.2.1, ok.2.2.1, ok.2.2.2.1⟩

/-- Run the recurrence over the same signed fields that define the table system. -/
def check (rows : Rows F) {rounds : Nat} (rs : Fin rounds → Fin (challengeWidth ens) → F) : Bool :=
  (channelSource ens hs header).check ⟨ens.channels.attach, List.mem_attach _⟩ (checkLocal d hs header) rows rs

theorem check_iff (rows : Rows F) {rounds : Nat} (rs : Fin rounds → Fin (challengeWidth ens) → F) :
    check d hs header rows rs = true ↔ Passes d hs header rows rs := by
  rw [check, passes_iff_source]
  exact ChannelSource.check_iff _ _ _ _ (checkLocal_iff d hs header) rows rs

/-- A valid opening passes every possible challenge, including a zero factor. -/
theorem passes_of_valid {rows : Rows F} (valid : Valid d hs header rows) {rounds : Nat}
    (rs : Fin rounds → Fin (challengeWidth ens) → F) : Passes d hs header rows rs := by
  rw [passes_iff_source]
  exact ChannelSource.passes_of_valid _ ((valid_iff_source d hs header _).mp valid) rs

variable [Fintype F] [SampleableType F]

/-- If any opening can pass then its local checks and channel shapes hold. An invalid
opening must therefore have a nonzero channel polynomial fixed before sampling. -/
theorem fixed_falseAcceptance {rows : Rows F} (bad : ¬ Valid d hs header rows) (rounds : Nat) :
    Pr{let rs ← $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)}[Passes d hs header rows rs] ≤
      ((degreeBound ens hs : ℝ≥0∞) / Fintype.card F) ^ rounds := by
  have h := CommittedChannels.fixed_falseAcceptance (channelSource ens hs header)
    (TableSystem.Local d hs header) rounds (degreeBound ens hs) (channel_bound hs header)
    (mt (valid_iff_source d hs header rows).mpr bad)
  exact (prEvent_mono _ _ _ fun rs pass => (passes_iff_source d hs header rows rs).mp pass).trans h

variable {PP C D S : Type} (cs : CommitmentScheme PP (Rows F) C D) (rounds : Nat)

/-- Adaptive, randomized openings pay the exact fixed-message error plus the binding loss. -/
theorem falseAcceptance_le (a : CommittedCheck.Prover PP (Rows F) C D S
    (Fin rounds → Fin (challengeWidth ens) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let p := CommittedCheck.falseAcceptance cs a draw (Valid d hs header) (Passes d hs header)
    p.toReal ≤ (((degreeBound ens hs : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
      Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal :=
  CommittedCheck.falseAcceptance_le cs a _ _ _
    (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by exact_mod_cast Fintype.card_ne_zero)))
    (fun _ bad => fixed_falseAcceptance d hs header bad rounds)

/-- On an unsatisfiable public statement the same bound holds for acceptance itself. -/
theorem falseStatement (impossible : ∀ rows, ¬ Valid d hs header rows)
    (a : CommittedCheck.Prover PP (Rows F) C D S (Fin rounds → Fin (challengeWidth ens) → F)) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    Pr{let o ← CommittedCheck.start cs a >>= CommittedCheck.resume cs a draw}[
      o.verified = true ∧ Passes d hs header o.message o.challenge].toReal ≤
      (((degreeBound ens hs : ℝ≥0∞) / Fintype.card F) ^ rounds).toReal +
        Real.sqrt (cs.bindingAdvantage (CommittedCheck.bindingProver cs a draw)).toReal := by
  have event : CommittedCheck.Wins (Valid d hs header) (Passes d hs header) =
      fun o : CommittedCheck.Response (Fin rounds → Fin (challengeWidth ens) → F) (Rows F) D =>
        o.verified = true ∧ Passes d hs header o.message o.challenge := by
    funext o
    simp [CommittedCheck.Wins, impossible]
  simpa only [CommittedCheck.falseAcceptance, event] using falseAcceptance_le d hs header cs rounds a

omit [Fintype F] in
/-- A perfectly correct scheme accepts an honest opening of a satisfying assignment surely. -/
theorem perfectCompleteness (correct : cs.PerfectlyCorrect) (rows : Rows F)
    (good : Valid d hs header rows) :
    let draw := $ᵗ (Fin rounds → Fin (challengeWidth ens) → F)
    let h := CommittedCheck.honest cs rows
    Pr{let o ← CommittedCheck.start cs h >>= CommittedCheck.resume cs h draw}[
      o.verified = true ∧ o.message = rows ∧ Passes d hs header o.message o.challenge] = 1 :=
  CommittedCheck.honest_perfectCompleteness cs _ correct rows _ (passes_of_valid d hs header good)

end CleanArkLib.CommittedTables
