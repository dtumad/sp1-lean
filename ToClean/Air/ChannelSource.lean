/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.BalanceScan

/-! # Signed interaction ledgers read from one assignment

A public installation fixes each channel's arity, number of physical positions and
choice of challenge coordinates. Its read function takes only an assignment, so all
interactions, including public verifier traffic, are fixed before the challenge.
An application proves that its local checks and these balances recover the intended
relation. The separate natural occurrence bounds belong to those local checks.
-/

@[expose] public section

namespace Clean.Air.Flat
open LogUpCircuit

/-- The same message `M` supplies every channel indexed by `I`. Repeated keys and zero
weights occupy separate positions. A round draws `d` independent field elements. -/
structure ChannelSource (F : Type) (I M : Type*) (d : Nat) where
  /-- Number of field coordinates in each message, excluding its weight. -/
  arity : I → Nat
  /-- Number of physical occurrences, including vacant and zero-weight slots. -/
  capacity : I → Nat
  /-- Distinct challenge coordinates for the offset and tuple entries of one channel.
  Different channels may reuse coordinates. -/
  position : (i : I) → Fin (arity i + 1) ↪ Fin d
  /-- `Thunk.pure` keeps a shared precomputation outside the channel loop.
  A plain curried getter lets the compiler move it inside the loop. -/
  prepare : M → Thunk ((i : I) → Input (arity i) (capacity i) F)

namespace ChannelSource

variable {F : Type} {I J M : Type*} {d rounds : Nat} (s : ChannelSource F I M d)

/-- Read a single ledger. A verifier scanning several channels can share the
assignment-dependent preparation by evaluating `prepare` once per opening. -/
def read (i : I) (m : M) : Input (s.arity i) (s.capacity i) F :=
  (s.prepare m).get i

/-- Select the channels to be scanned, keeping both the opening and its coordinates fixed. -/
def reindex (f : J → I) : ChannelSource F J M d where
  arity := s.arity ∘ f
  capacity := s.capacity ∘ f
  position j := s.position (f j)
  prepare m :=
    let rows := s.prepare m
    Thunk.pure fun j => rows.get (f j)

/-- Combine disjoint channel registries over the same assignment and challenge.
The two families may have unrelated arities, capacities and coefficient maps. -/
def append (t : ChannelSource F J M d) : ChannelSource F (I ⊕ J) M d where
  arity := Sum.elim s.arity t.arity
  capacity := Sum.elim s.capacity t.capacity
  position
    | .inl i => s.position i
    | .inr j => t.position j
  prepare m :=
    let left := s.prepare m
    let right := t.prepare m
    Thunk.pure fun
    | .inl i => left.get i
    | .inr j => right.get j

variable [FiniteField F]

/-- Deterministic acceptance of one opening. -/
def Valid (localOK : M → Prop) (m : M) : Prop :=
  localOK m ∧ ∀ i, Balanced (s.read i m)

/-- Each channel uses an injective selection of the same round's coefficients. -/
def Passes (localOK : M → Prop) (m : M) (rs : Fin rounds → Fin d → F) : Prop :=
  localOK m ∧ ∀ i j, Fingerprint.check (s.read i m) (rs j ∘ s.position i) = 0

theorem valid_append_iff (t : ChannelSource F J M d) (localOK : M → Prop) (m : M) :
    (s.append t).Valid localOK m ↔ s.Valid localOK m ∧ ∀ j, Balanced (t.read j m) := by
  simp only [Valid, Sum.forall, and_assoc]
  rfl

theorem passes_append_iff (t : ChannelSource F J M d) (localOK : M → Prop)
    (m : M) (rs : Fin rounds → Fin d → F) :
    (s.append t).Passes localOK m rs ↔ s.Passes localOK m rs ∧
      ∀ i j, Fingerprint.check (t.read i m) (rs j ∘ t.position i) = 0 := by
  simp only [Passes, Sum.forall, and_assoc]
  rfl

/-- Run all rounds on each ledger as it is read. An enumeration must visit every
channel. No partial numerators or denominators need to be supplied by the prover. -/
def checkWith
    (scan : (i : I) → Input (s.arity i) (s.capacity i) F → (Fin (s.arity i + 1) → F) → F)
    (channels : {ids : List I // ∀ i : I, i ∈ ids}) (test : M → Bool)
    (m : M) (rs : Fin rounds → Fin d → F) : Bool :=
  test m &&
    let rows := s.prepare m
    channels.val.all fun i =>
      let x := rows.get i
      (List.finRange rounds).all fun j => decide (scan i x (rs j ∘ s.position i) = 0)

theorem checkWith_iff
    (scan : (i : I) → Input (s.arity i) (s.capacity i) F → (Fin (s.arity i + 1) → F) → F)
    (channels : {ids : List I // ∀ i : I, i ∈ ids}) (test : M → Bool)
    (m : M) (rs : Fin rounds → Fin d → F) :
    s.checkWith scan channels test m rs = true ↔
      test m = true ∧ ∀ i j, scan i (s.read i m) (rs j ∘ s.position i) = 0 := by
  simp [checkWith, read, channels.property]

/-- Check the original numerator with one factor for every physical occurrence. -/
def check (channels : {ids : List I // ∀ i : I, i ∈ ids}) (test : M → Bool)
    (m : M) (rs : Fin rounds → Fin d → F) : Bool :=
  s.checkWith (fun _ => Fingerprint.check) channels test m rs

/-- The streaming verifier decides the same predicate on every assignment. -/
theorem check_iff (channels : {ids : List I // ∀ i : I, i ∈ ids}) (test : M → Bool)
    (localOK : M → Prop) (test_ok : ∀ m, test m = true ↔ localOK m)
    (m : M) (rs : Fin rounds → Fin d → F) :
    s.check channels test m rs = true ↔ s.Passes localOK m rs := by
  simp only [check, checkWith_iff, Passes, test_ok]

/-- The deterministic scan is equivalent to letting the prover supply all Clean
prefix witnesses after seeing the entire sequence of challenges. -/
theorem passes_iff_prefixes (localOK : M → Prop) (m : M) (rs : Fin rounds → Fin d → F) :
    s.Passes localOK m rs ↔ localOK m ∧ ∀ i j,
      ∃ t, (Fingerprint.circuit (F := F) (s.arity i) (s.capacity i)).Spec
        (Vector.ofFn (rs j ∘ s.position i), s.read i m, t) := by
  simp [Passes, Fingerprint.circuit, Function.comp_def]

/-- Every valid opening passes every challenge, including a zero denominator. -/
theorem passes_of_valid {localOK : M → Prop} {m : M} (good : s.Valid localOK m)
    (rs : Fin rounds → Fin d → F) : s.Passes localOK m rs :=
  ⟨good.1, fun i _ => Fingerprint.check_of_balanced (good.2 i) _⟩

end ChannelSource
end Clean.Air.Flat
