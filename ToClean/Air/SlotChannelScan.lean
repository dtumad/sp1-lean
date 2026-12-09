module

public import ToClean.Air.ChannelScan
public import ToClean.Air.SlotCircuit

/-! # Fixed-ledger channel challenges for a flat ensemble

The challenge circuit derives its messages from the same physical assignment as
the exact verifier. At a valid opening of the table blocks and header, its formal
balance polynomial vanishes exactly when the native witness balances this channel.
-/

@[expose] public section

namespace Air.Flat.SlotEnsemble
open LogUpCircuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- All verifier and table slots for one registered channel, in physical order. -/
def channelSlots (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F) :=
  (ledger ens caps).filter (fun i => i.channel.name == ch.name)

/-- Install one challenge check over the public capacity layout. All ledger
coordinates use the same private cells as the original exact channel assertion. -/
def channelScan (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : RawChannel F)
    (registered : ch ∈ ens.channels) :=
  ChannelWiring.scan (width ens caps) ch.arity (channelSlots ens caps ch) (channel_shape ens caps ch registered)

/-- The ledger for this registered channel is a deterministic read of the committed cells. -/
def channelInput (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (ch : {c // c ∈ ens.channels}) (cells : Vector F (width ens caps)) :=
  ChannelWiring.inputValues (channelSlots ens caps ch.val) (channel_shape ens caps _ ch.property) cells

/-- Prefixes may be chosen after the challenge. Their existence is precisely
the zero test for the polynomial of the opened rows. -/
theorem channelScan_iff (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (ch : {c // c ∈ ens.channels}) (cells : Vector F (width ens caps)) (r : Fin (ch.val.arity + 1) → F) :
    (∃ t, (channelScan ens caps ch.val ch.property).Spec (Vector.ofFn r, cells, t)) ↔
      MvPolynomial.eval r (Fingerprint.polynomial (channelInput ens caps ch cells)) = 0 := by
  simp [channelScan, ChannelWiring.scan, FormalAssertion.contramap, Fingerprint.circuit,
    Fingerprint.check_eq_eval, channelInput]

/-- The exact native predicate factors into the shared row assertion and a
zero polynomial for each installed channel, on the very same physical opening. -/
theorem accepts_iff_polynomials [ComputableRingChar F] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (setup : (circuit? ens caps).isSome = true) (cells : Vector F (width ens caps)) :
    Accepts ens caps cells ↔ (FormalAssertion.all (rowAssertions ens caps)).Spec cells ∧
      ∀ ch : {c // c ∈ ens.channels}, Fingerprint.polynomial (channelInput ens caps ch cells) = 0 := by
  obtain ⟨_, bounded, fit⟩ := (circuit?_isSome_iff ens caps).mp setup
  refine (arithmetic_iff ens caps cells bounded fit).trans ?_
  rw [rowAssertions_spec, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  simp only [Subtype.forall, channel?, ChannelWiring.forChannel?_iff, channelInput,
    Fingerprint.polynomial_eq_zero_iff, ChannelWiring.balanced_inputValues, channelSlots, List.filter_map,
    Function.comp_def, AbstractInteraction.eval_channel]
  exact forall₂_congr fun ch reg => and_iff_right (channel_shape ens caps ch reg)

/-- Maximum of a public per-channel parameter, including an empty registry. -/
def channelMaximum (ens : Ensemble F P) (f : RawChannel F → Nat) :=
  (0 :: ens.channels.map f).max (by simp)

theorem le_channelMaximum (ens : Ensemble F P) (f : RawChannel F → Nat) (ch : {c // c ∈ ens.channels}) :
    f ch.val ≤ channelMaximum ens f :=
  List.le_max_of_mem (List.mem_cons_of_mem 0 (List.mem_map_of_mem ch.property))

/-- One public challenge vector supplies a prefix of coefficients to each channel. -/
abbrev challengeWidth (ens : Ensemble F P) := channelMaximum ens (fun c => c.arity + 1)

/-- Include a channel coefficient in the verifier’s common challenge vector. -/
def challengeIndex (ens : Ensemble F P) (ch : {c // c ∈ ens.channels}) :
    Fin (ch.val.arity + 1) → Fin (challengeWidth ens) :=
  Fin.castLE (le_channelMaximum ens (fun c => c.arity + 1) ch)

/-- A channel gets one private prefix opening, with exactly its installed length. -/
def channelPrefixes (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (ch : {c // c ∈ ens.channels}) : ProvableStruct.WithProvableType :=
  ⟨Fingerprint.Prefixes (channelSlots ens caps ch.val).length, inferInstance⟩

/-- Connect one channel to the common challenge and physical assignment. -/
def scanAt (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) (ch : {c // c ∈ ens.channels}) :
    FormalAssertion F (ProvablePair (ProvablePair (fields (challengeWidth ens)) (fields (width ens caps)))
      (channelPrefixes ens caps ch).type) :=
  let select {A : Type} (v : Vector A (challengeWidth ens)) :=
    Vector.ofFn fun i => v[(challengeIndex ens ch i).val]
  (channelScan ens caps ch.val ch.property).contramap
    (fun x => (select x.1.1, x.1.2, x.2)) (fun x => (select x.1.1, x.1.2, x.2))
    (fun env x => by
      simp [select, channelPrefixes, circuit_norm, ProvableType.getElem_eval_fields]
      rfl)

/-- A single Clean assertion checks all channels in one round. Rows and random
coefficients are shared. Only the private prefix cells are packed per channel. -/
def roundScan (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :=
  FormalAssertion.registry (channelPrefixes ens caps) (scanAt ens caps) ens.channels.attach

/-- Acceptance of the compiled registry, with arbitrary auxiliary cells, is
exactly simultaneous vanishing at the respective prefixes of one challenge. -/
theorem roundScan_iff (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) (r : Fin (challengeWidth ens) → F) :
    (∃ t, (roundScan ens caps).Spec ((Vector.ofFn r, cells), t)) ↔ ∀ ch : {c // c ∈ ens.channels},
      MvPolynomial.eval (r ∘ challengeIndex ens ch) (Fingerprint.polynomial (channelInput ens caps ch cells)) = 0 := by
  rw [roundScan, FormalAssertion.registry_exists_iff]
  simp only [List.mem_attach, true_implies]
  apply forall_congr'
  intro ch
  simp [scanAt, channelPrefixes, channelScan, ChannelWiring.scan, FormalAssertion.contramap, Fingerprint.circuit,
    Fingerprint.check_eq_eval, channelInput, challengeIndex, Fin.castLE, Function.comp_def]

/-- Generate the private opening in a single scan per channel, in registry order. -/
def roundPrefixes (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) (r : Fin (challengeWidth ens) → F) :=
  FormalAssertion.registryInputs.ofFn (channelPrefixes ens caps)
    (fun ch => Fingerprint.prefixes (channelInput ens caps ch cells) (r ∘ challengeIndex ens ch)) ens.channels.attach

/-- Every accepting round can use the generated opening. -/
theorem roundPrefixes_spec (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) (r : Fin (challengeWidth ens) → F) :
    (roundScan ens caps).Spec ((Vector.ofFn r, cells), roundPrefixes ens caps cells r) ↔
      ∃ t, (roundScan ens caps).Spec ((Vector.ofFn r, cells), t) := by
  rw [roundScan_iff]
  refine (FormalAssertion.registry_ofFn_spec (channelPrefixes ens caps) (scanAt ens caps)
    (fun ch => Fingerprint.prefixes (channelInput ens caps ch cells) (r ∘ challengeIndex ens ch))
    ens.channels.attach (Vector.ofFn r, cells)).trans ?_
  simp [scanAt, channelPrefixes, channelScan, ChannelWiring.scan, FormalAssertion.contramap, Fingerprint.circuit,
    Fingerprint.check_eq_eval, channelInput, challengeIndex, Fin.castLE, Function.comp_def]

/-- The polynomial of an opened physical assignment characterizes per-message balance
of precisely the occupied native rows, with the original verifier interactions. -/
theorem channelPolynomial_iff (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (cells : Vector F (width ens caps)) (w : EnsembleWitness ens) (ch : RawChannel F) (registered : ch ∈ ens.channels) :
    let env := Environment.fromArray cells.toArray (.empty F)
    eval env (varFromOffset (fields (size P)) 0 : Var (fields (size P)) F) = toElements w.publicInput →
    rows ens caps env = w.tables.map Table.table → (∀ b ∈ blocks ens caps, b.Checked env) →
    (Fingerprint.polynomial (ChannelWiring.inputValues (channelSlots ens caps ch)
      (channel_shape ens caps ch registered) cells) = 0 ↔ LogUpBalanced (w.interactionsWith ch)) := by
  intro env header opened checked
  refine (Fingerprint.polynomial_eq_zero_iff _).trans ((ChannelWiring.balanced_inputValues
    (channelSlots ens caps ch) (channel_shape ens caps ch registered) cells).trans ?_)
  apply forall_congr'
  intro key
  have same := balance_witness ens caps env w header opened checked ch registered key
  simp only [List.filter_map, Function.comp_def, AbstractInteraction.eval_channel] at same
  exact ⟨same.symm.trans, same.trans⟩

end Air.Flat.SlotEnsemble
