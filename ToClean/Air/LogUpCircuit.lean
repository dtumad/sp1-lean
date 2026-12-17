module

public import Clean.Air.FlatEnsemble
public import Clean.Gadgets.IsEqual
public import ToClean.Circuit.ExpressionSum

/-! # Arithmetic balance for one fixed-size channel ledger

Clean's LogUp balance predicate groups occurrences by their complete message. Its R1CS
backend accepts arithmetic assertions. A fixed-capacity ledger can compare every pair
of messages with Clean's equality circuit, then assert the signed sum for each occupied
message class. Zero-weight slots may carry arbitrary messages.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.LogUpCircuit
open Circuit

variable {F : Type} [FiniteField F] [DecidableEq F] {slots : Nat}

/-- Message coordinates followed by signed multiplicities for all public slots. -/
abbrev Input (width slots : Nat) := ProvablePair (ProvableVector (fields width) slots) (fields slots)

/-- Exact signed balance at every message occurring in the ledger. -/
def Balanced {width slots : Nat} (input : Input width slots F) : Prop :=
  ∀ i : Fin slots, (∑ j : Fin slots, if input.1[j] = input.1[i] then input.2[j] else 0) = 0

instance {width slots : Nat} (input : Input width slots F) : Decidable (Balanced input) := by
  unfold Balanced
  infer_instance

private theorem balanceOf_eq_sum (rows : List (Interaction F)) (message : Array F) :
    balanceOf rows message = (rows.map fun row => if row.msg = message then row.signedMult else 0).sum := by
  induction rows with
  | nil => rfl
  | cons row rest ih => by_cases hit : row.msg = message <;> simp [balanceOf_cons, ih, hit]

/-- Encoding every occurrence with its full payload and signed multiplicity reproduces
Clean's LogUp predicate, including repeated and zero-weight occurrences. The independent
physical occurrence bound can be checked once on the public slot capacity. -/
theorem balanced_iff_logUp {width slots : Nat} (input : Input width slots F) (rows : Fin slots → Interaction F)
    (messages : ∀ i, (rows i).msg = input.1[i].toArray)
    (weights : ∀ i, (rows i).signedMult = input.2[i]) :
    Balanced input ↔ LogUpBalanced (List.ofFn rows) := by
  have sums (key : Array F) : balanceOf (List.ofFn rows) key =
      ∑ j : Fin slots, if input.1[j].toArray = key then input.2[j] else 0 := by
    simp [balanceOf_eq_sum, List.map_ofFn, List.sum_ofFn, Function.comp_def, messages, weights]
  simp only [LogUpBalanced, sums]
  constructor
  · intro checked key
    by_cases present : ∃ i : Fin slots, input.1[i].toArray = key
    · obtain ⟨i, rfl⟩ := present
      simpa using checked i
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => present ⟨j, h⟩)
  · intro checked i
    simpa using checked input.1[i].toArray

/-- A neutral physical occurrence of the requested public message width. -/
def padding (ch : RawChannel F) : Interaction F :=
  ⟨ch, .push, 0, (Vector.replicate ch.arity 0).toArray, Vector.size_toArray _⟩

/-- Extend a ledger to the slot capacity with neutral occurrences. -/
def padded (ch : RawChannel F) (slots : Nat) (rows : List (Interaction F)) :=
  rows ++ List.replicate (slots - rows.length) (padding ch)

private theorem padded_balanced (ch : RawChannel F) (slots : Nat) (rows : List (Interaction F)) :
    LogUpBalanced (padded ch slots rows) ↔ LogUpBalanced rows := by
  have zero : (padding ch).signedMult = 0 := rfl
  simp [LogUpBalanced, balanceOf_eq_sum, padded, zero]

/-- Project a homogeneous physical ledger into the assertion's two input vectors. -/
def encode (width : Nat) (rows : Vector (Interaction F) slots)
    (widths : ∀ i : Fin slots, rows[i].msg.size = width) : Input width slots F :=
  (Vector.ofFn (fun i => ⟨rows[i].msg, widths i⟩), rows.map (·.signedMult))

private theorem encode_iff (width : Nat) (rows : Vector (Interaction F) slots) (widths) :
    Balanced (encode width rows widths) ↔ LogUpBalanced rows.toList := by
  have eq := balanced_iff_logUp (encode width rows widths) (fun i => rows[i.val])
    (fun i => by simp [encode]) (fun i => by simp [encode])
  rwa [← Vector.toList_ofFn, Vector.ofFn_getElem] at eq

/-- Materialize an entire routed channel ledger at a public capacity. The size and
arity checks precede conversion. Each extra slot has zero weight and a zero message. -/
def pack? (ch : RawChannel F) (slots : Nat) (rows : List (Interaction F)) : Option (Input ch.arity slots F) :=
  let data := padded ch slots rows
  if size : data.length = slots then
    let v : Vector (Interaction F) slots := ⟨data.toArray, by simpa using size⟩
    if width : ∀ i : Fin slots, v[i].msg.size = ch.arity then some (encode ch.arity v width) else none
  else none

/-- A successful encoding checks the balance of the original variable-length ledger. -/
theorem pack?_balanced {ch : RawChannel F} {slots : Nat} {rows : List (Interaction F)} {input}
    (packed : pack? ch slots rows = some input) : Balanced input ↔ LogUpBalanced rows := by
  unfold pack? at packed
  dsimp only at packed
  split at packed
  next size =>
    split at packed
    next width =>
      cases Option.some.inj packed
      exact (encode_iff ..).trans (padded_balanced ch slots rows)
    next => contradiction
  next => contradiction

omit [DecidableEq F] in
/-- Every well-shaped ledger within capacity has a fixed-length encoding. -/
theorem pack?_isSome (ch : RawChannel F) (slots : Nat) (rows : List (Interaction F))
    (room : rows.length ≤ slots) (shape : ∀ r ∈ rows, r.msg.size = ch.arity) :
    (pack? ch slots rows).isSome = true := by
  have size : (padded ch slots rows).length = slots := by
    simp only [padded, List.length_append, List.length_replicate]
    omega
  have shape' : ∀ r ∈ padded ch slots rows, r.msg.size = ch.arity := by
    intro r mem
    rcases List.mem_append.mp mem with real | extra
    · exact shape r real
    · obtain rfl := (List.mem_replicate.mp extra).2
      exact (padding ch).same_size
  unfold pack?
  dsimp only
  rw [dite_eq_left size]
  simp only [Option.isSome_dite]
  intro i
  exact shape' _ (List.getElem_mem ..)

/-- Extract a fixed-capacity input from the complete physical ledger, including
verifier interactions, in Clean's native channel order. -/
def ofWitness? {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}
    (w : EnsembleWitness ens) (ch : RawChannel F) (slots : Nat) : Option (Input ch.arity slots F) :=
  pack? ch slots (w.interactions.filter fun r => r.channel.name == ch.name)

/-- A registered channel fits this arithmetic assertion exactly when its real occurrence
count is within the public capacity and its native field sums balance. -/
theorem ofWitness?_iff {PublicIO : TypeMap} [ProvableType PublicIO] {ens : Ensemble F PublicIO}
    (w : EnsembleWitness ens) (ch : RawChannel F) (registered : ch ∈ ens.channels) (slots : Nat) :
    (∃ input, ofWitness? w ch slots = some input ∧ Balanced input) ↔
      (w.interactionsWith ch).length ≤ slots ∧ LogUpBalanced (w.interactionsWith ch) := by
  rw [ofWitness?, ← w.interactionsWith_eq_filter_name registered]
  constructor
  · rintro ⟨input, packed, ok⟩
    refine ⟨?_, (pack?_balanced packed).mp ok⟩
    unfold pack? at packed
    dsimp only at packed
    split at packed
    next size =>
      simp only [padded, List.length_append, List.length_replicate] at size
      omega
    next => contradiction
  · rintro ⟨room, balanced⟩
    have shape (r) (mem : r ∈ w.interactionsWith ch) : r.msg.size = ch.arity :=
      r.same_size.trans (congrArg RawChannel.arity (EnsembleWitness.channel_eq_of_mem_interactionsWith mem))
    obtain ⟨input, packed⟩ := Option.isSome_iff_exists.mp (pack?_isSome ch slots _ room shape)
    exact ⟨input, packed, (pack?_balanced packed).mpr balanced⟩

/-- Checking each registered ledger at its capacity recovers all signed balances
and bounds the number of physical occurrences on every channel. -/
theorem allChannels_iff [ComputableRingChar F] {PublicIO : TypeMap} [ProvableType PublicIO]
    {ens : Ensemble F PublicIO} (w : EnsembleWitness ens) (capacity : RawChannel F → Nat) :
    (∀ ch ∈ ens.channels, ∃ input, ofWitness? w ch (capacity ch) = some input ∧ Balanced input) ↔
      (∀ ch ∈ ens.channels, (w.interactionsWith ch).length ≤ capacity ch) ∧ w.Balanced .logUp := by
  constructor
  · intro checks
    exact ⟨fun ch mem => ((ofWitness?_iff w ch mem _).mp (checks ch mem)).1,
      fun ch mem => ((ofWitness?_iff w ch mem _).mp (checks ch mem)).2⟩
  · rintro ⟨room, balance⟩ ch mem
    exact (ofWitness?_iff w ch mem _).mpr ⟨room ch mem, balance ch mem⟩

/-- Compare complete messages at every pair of slots and assert each class sum. -/
def main (width slots : Nat) (input : Var (Input width slots) F) : Circuit F Unit := do
  let sums ← Circuit.map input.1 fun key => do
    let eqs ← Circuit.map input.1 fun candidate =>
      Gadgets.IsEqual.circuit (α := fields width) (candidate, key)
    return Expression.sum (Vector.ofFn fun j : Fin slots => eqs[j] * input.2[j])
  Circuit.forEach sums assertZero

/-- An arithmetic assertion for the signed-channel balance condition. -/
def circuit (width slots : Nat) : FormalAssertion F (Input width slots) where
  main := main width slots
  Spec := Balanced
  soundness := by
    circuit_proof_start [Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions]
    subst input
    obtain ⟨mask, sums⟩ := h_holds
    intro i
    simpa [Vector.getElem_mapIdx, circuit_norm, mask, ite_mul] using sums i
  completeness := by
    circuit_proof_start [Gadgets.IsEqual.circuit, Gadgets.IsEqual.Spec, Gadgets.IsEqual.Assumptions]
    subst input
    intro i
    simpa [Vector.getElem_mapIdx, circuit_norm, h_env, ite_mul] using h_spec i

end Clean.Air.Flat.LogUpCircuit
