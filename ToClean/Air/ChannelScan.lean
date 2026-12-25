module

public import ToClean.Air.BalanceScan
public import ToClean.Air.ChannelWiring
public import ToClean.Circuit.AssertionList

/-! # A channel scan wired to its source rows

A verifier can bind physical cells before issuing challenges. Both the exact
channel assertion and its randomized scan then read the same source expressions
for every message and multiplicity. Only the prefix scan is challenge-dependent.
-/

@[expose] public section

namespace Clean.Air.Flat.ChannelWiring
open Circuit LogUpCircuit

variable {F : Type} [FiniteField F] {width arity : Nat}

/-- Challenge, source cells and challenge-dependent partial numerators and denominators. -/
abbrev ScanInput (width arity slots : Nat) :=
  ProvablePair (fields (arity + 1)) (ProvablePair (fields width) (Fingerprint.Prefixes slots))

/-- Wire a prefix assertion to the signed messages of an installed channel. -/
def wireScan (width : Nat) (xs : List (AbstractInteraction F)) (shape : ∀ i ∈ xs, i.channel.arity = arity)
    (a : FormalAssertion F (Fingerprint.ScanInput arity xs.length)) :
    FormalAssertion F (ScanInput width arity xs.length) :=
  a.contramap
    (fun x => (x.1, inputWires xs shape x.2.1, x.2.2))
    (fun x => (x.1, inputValues xs shape x.2.1, x.2.2)) (fun env x => by
      have same := eval_input xs shape x.2.1 env
      simpa only [circuit_norm, Prod.mk.injEq, true_and, and_true] using same)

/-- The installed channel's scan consumes expressions wired to the physical assignment. -/
def scan (width arity : Nat) (xs : List (AbstractInteraction F)) (shape : ∀ i ∈ xs, i.channel.arity = arity) :
    FormalAssertion F (ScanInput width arity xs.length) :=
  wireScan width xs shape (Fingerprint.circuit arity xs.length)

/-- Balanced physical interactions admit an opening at every challenge. -/
theorem scan_complete (xs : List (AbstractInteraction F)) (shape : ∀ i ∈ xs, i.channel.arity = arity)
    (cells : Vector F width) (balanced : LogUpBalanced (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))))
    (r : Fin (arity + 1) → F) :
    ∃ t, (scan width arity xs shape).Spec (Vector.ofFn r, cells, t) := by
  simpa [scan, wireScan, FormalAssertion.contramap, Fingerprint.circuit] using
    Fingerprint.check_of_balanced ((balanced_inputValues xs shape cells).mpr balanced) r

/-- With fixed source cells, the false acceptance bound applies even if every prefix
cell is chosen after seeing the challenge. -/
theorem scan_falseAcceptance [Fintype F] (xs : List (AbstractInteraction F)) (shape : ∀ i ∈ xs, i.channel.arity = arity)
    (cells : Vector F width) (bad : ¬ LogUpBalanced (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F))))) :
    open scoped Classical in
    (Finset.univ.filter (fun r : Fin (arity + 1) → F =>
      ∃ t, (scan width arity xs shape).Spec (Vector.ofFn r, cells, t))).card /
      ((Fintype.card F : ℚ≥0) ^ (arity + 1)) ≤ (xs.length - 1 : ℕ) / (Fintype.card F : ℚ≥0) := by
  classical
  simpa [scan, wireScan, FormalAssertion.contramap, Fingerprint.circuit] using
    Fingerprint.false_acceptance_le (mt (balanced_inputValues xs shape cells).mp bad)

end Clean.Air.Flat.ChannelWiring
