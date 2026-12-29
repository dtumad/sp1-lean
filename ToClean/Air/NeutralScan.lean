/-
Authors: Devon Tuma
-/
module

public import ToClean.Air.NeutralPolynomial
public import ToClean.Air.ChannelScan
public import ToClean.Air.ChannelSource

/-! # Clean prefix assertions for masked channel scans

An existing selector can drive the assertion when the enclosing circuit already
proves bitness and zero weight on disabled rows. Otherwise derive the selector
with a checked zero test. Both assertions use the same prefix recurrence.
-/

@[expose] public section

namespace Clean.Air.Flat.LogUpCircuit.Fingerprint.Neutral
open Circuit

variable {F : Type} [FiniteField F] {w n : Nat}
variable (x : Input w n F) (s : Finset (Fin n)) (e : Fin n → F)

/-- Reuse the original scan at arity one with fixed coefficients (1, 1).
Its linear form is one minus the supplied coordinate. -/
def payload (r : Fin (w+1) → F) : Input 1 n F :=
  (Vector.ofFn fun i => Vector.ofFn fun _ => e i * (1 - linear r x.1[i]), x.2)

theorem check_payload (r : Fin (w+1) → F) :
    check (payload x e r) (fun _ => 1) = scan x e r := by
  have eq (i : Fin n) :
      linear (fun _ => (1 : F)) (payload x e r).1[i] = 1 + e i * (linear r x.1[i] - 1) := by
    simp [linear, payload]
    ring
  simp only [check, scan, eq]
  rfl

private theorem evalKeys (env : Environment F) (f : Fin n → Expression F) :
    eval env (Vector.ofFn (fun i => Vector.ofFn (fun _ => f i)) : ProvableVector (fields 1) n (Expression F)) =
      Vector.ofFn (fun i => Vector.ofFn (fun _ => env (f i))) := by
  simp [eval_vector (α := fields 1), Vector.map_ofFn, Function.comp_def, circuit_norm]

/-- A preexisting Boolean selector lets the caller avoid all additional inverse witnesses.
The weight must vanish on disabled rows. The lemmas below state these two obligations. -/
abbrev Flagged (w n : Nat) := ProvablePair (fields n) (ScanInput w n)

/-- Run the prefix scan with factor one at every slot disabled by the supplied mask. -/
def flagged (w n : Nat) : FormalAssertion F (Flagged w n) :=
  (Fingerprint.circuit 1 n).contramap
    (fun y =>
      let p := y.2
      let keys := Vector.ofFn fun i : Fin n =>
        let d := p.1[0] - Expression.sum (Vector.ofFn fun j : Fin w => p.2.1.1[i][j] * p.1[j.succ])
        Vector.ofFn fun _ : Fin 1 => y.1[i] * (1 - d)
      (Vector.ofFn fun _ => 1, (keys, p.2.1.2), p.2.2))
    (fun y => (Vector.ofFn fun _ => 1, payload y.2.2.1 (fun i => y.1[i]) (fun i => y.2.1[i]), y.2.2.2))
    (fun _ _ => by simp [evalKeys, circuit_norm, payload, linear])

theorem flagged_iff (r : Fin (w+1) → F) :
    (∃ t, (flagged (F := F) w n).Spec (Vector.ofFn e, Vector.ofFn r, x, t)) ↔ scan x e r = 0 := by
  simp [flagged, FormalAssertion.contramap, Fingerprint.circuit, check_payload]

theorem flagged_complete (bits : ∀ i, e i = if i ∈ s then 1 else 0)
    (off : ∀ i ∉ s, x.2[i] = 0) (good : Balanced x) (r : Fin (w+1) → F) :
    ∃ t, (flagged (F := F) w n).Spec (Vector.ofFn e, Vector.ofFn r, x, t) :=
  (flagged_iff x e r).mpr (complete x s e bits off good r)

/-- If there is no public bound on occupied positions beyond raw capacity,
use the signed weights already present in the ledger to derive a unique selector. -/
def main (w n : Nat) (p : Var (ScanInput w n) F) : Circuit F Unit := do
  let z ← Circuit.map p.2.1.2 fun x => Gadgets.IsZeroField.circuit x
  assertion (flagged w n) (Vector.ofFn (fun i => 1 - z[i]), p)

/-- The signed weights determine the selectors for all challenges. -/
def circuit (w n : Nat) : FormalAssertion F (ScanInput w n) where
  main := main w n
  computableWitnesses := by computable_witnesses
  Spec y := (Fingerprint.circuit 1 n).Spec
    (Vector.ofFn fun _ => 1, payload y.2.1 (enable y.2.1) (fun i => y.1[i]), y.2.2)
  soundness := by
    circuit_proof_start [Gadgets.IsZeroField.circuit, flagged, FormalAssertion.contramap, Fingerprint.circuit]
    subst input
    obtain ⟨mask, ok⟩ := h_holds
    simpa [Vector.getElem_mapIdx, circuit_norm, mask, enable, payload, linear] using ok
  completeness := by
    circuit_proof_start [Gadgets.IsZeroField.circuit, flagged, FormalAssertion.contramap, Fingerprint.circuit]
    subst input
    simpa [Vector.getElem_mapIdx, circuit_norm, h_env, enable, payload, linear] using h_spec

theorem exists_prefix (r : Fin (w+1) → F) :
    (∃ t, (circuit (F := F) w n).Spec (Vector.ofFn r, x, t)) ↔ scan x (enable x) r = 0 := by
  simp [circuit, Fingerprint.circuit, check_payload]

theorem honest (good : Balanced x) (r : Fin (w+1) → F) :
    (circuit (F := F) w n).Spec (Vector.ofFn r, x, prefixes (payload x (enable x) r) (fun _ => 1)) := by
  simp [circuit, Fingerprint.circuit, check_payload, complete x (active x) _ (enabled x) (disabled x) good]

variable {width : Nat} (xs : List (AbstractInteraction F)) (shape : ∀ i ∈ xs, i.channel.arity = w)
    (cells : Vector F width)

/-- Read the signed ledger from the original physical cells. -/
def wired (width : Nat) : FormalAssertion F (ChannelWiring.ScanInput width w xs.length) :=
  ChannelWiring.wireScan width xs shape (circuit w xs.length)

theorem wired_complete (good : LogUpBalanced (xs.map (AbstractInteraction.eval (.fromArray cells.toArray (.empty F)))))
    (r : Fin (w+1) → F) :
    ∃ t, (wired xs shape width).Spec (Vector.ofFn r, cells, t) :=
  ⟨_, honest _ ((ChannelWiring.balanced_inputValues xs shape cells).mpr good) r⟩

end Clean.Air.Flat.LogUpCircuit.Fingerprint.Neutral

namespace Clean.Air.Flat.ChannelSource
open LogUpCircuit Fingerprint.Neutral

variable {F : Type} [FiniteField F] {I M : Type*} {d rounds : Nat} (s : ChannelSource F I M d)

/-- With masks derived from the opening, only nonzero weights contribute factors. -/
def PassesMasked (localOK : M → Prop) (m : M) (rs : Fin rounds → Fin d → F) : Prop :=
  localOK m ∧ ∀ i j,
    let x := s.read i m
    scan x (enable x) (rs j ∘ s.position i) = 0

/-- The same prepared source and verifier traversal support the masked recurrence. -/
def checkMasked (channels : {ids : List I // ∀ i : I, i ∈ ids}) (test : M → Bool)
    (m : M) (rs : Fin rounds → Fin d → F) : Bool :=
  s.checkWith (fun _ x => scan x (enable x)) channels test m rs

theorem checkMasked_iff (channels : {ids : List I // ∀ i : I, i ∈ ids}) (test : M → Bool)
    (localOK : M → Prop) (test_ok : ∀ m, test m = true ↔ localOK m)
    (m : M) (rs : Fin rounds → Fin d → F) :
    s.checkMasked channels test m rs = true ↔ s.PassesMasked localOK m rs := by
  simp only [checkMasked, checkWith_iff, PassesMasked, test_ok]

theorem passesMasked_iff_prefixes (localOK : M → Prop) (m : M) (rs : Fin rounds → Fin d → F) :
    s.PassesMasked localOK m rs ↔ localOK m ∧ ∀ i j,
      ∃ t, (Fingerprint.Neutral.circuit (F := F) (s.arity i) (s.capacity i)).Spec
        (Vector.ofFn (rs j ∘ s.position i), s.read i m, t) := by
  simp only [PassesMasked, exists_prefix]

theorem passesMasked_of_valid {localOK : M → Prop} {m : M} (good : s.Valid localOK m)
    (rs : Fin rounds → Fin d → F) : s.PassesMasked localOK m rs :=
  ⟨good.1, fun i _ => complete _ _ _ (enabled _) (disabled _) (good.2 i) _⟩

end Clean.Air.Flat.ChannelSource
