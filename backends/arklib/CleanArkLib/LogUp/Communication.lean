/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.LogUp.CombinedScan
public import CompPoly.Univariate.Bytes
public import CompPoly.Univariate.ToPoly.Degree

/-! # Fixed field encodings for the dense signed lookup

The degree-five messages have six coefficients, including the leading zeros
needed for a shorter message. The prover also sends its entire auxiliary
column. The public coins are counted independently. These are field counts
for the current protocol, excluding the original commitment and opening.
-/

@[expose] public section

namespace CleanArkLib.LogUp.Combined
open Clean Circuit CompPoly

variable {F : Type} [FiniteField F] {w n : Nat}

/-- Reuse CompPoly's canonical coefficient encoding. -/
def messageFields (g : Message F) : Vector F 6 :=
  CPolynomial.coeffVector (5+1) ⟨g.val, by
    rw [CPolynomial.degreeLT_succ_eq_degreeLE, CPolynomial.mem_degreeLE]
    exact g.property⟩

def fromMessageFields (v : Vector F 6) : Message F :=
  let g := CPolynomial.ofCoeffVector (5+1) v
  ⟨g.val, by
    rw [← CPolynomial.mem_degreeLE, ← CPolynomial.degreeLT_succ_eq_degreeLE]
    exact g.property⟩

theorem message_roundtrip (g : Message F) : fromMessageFields (messageFields g) = g := by
  apply Subtype.ext
  simp only [fromMessageFields, messageFields, CPolynomial.ofCoeffVector_coeffVector]

/-- One full column and 'n' round messages. -/
def proofWidth (n : Nat) := 2 ^ n + n * 6

abbrev ProofFields (n : Nat) :=
  ProvablePair (fields (2 ^ n)) (ProvableVector (fields 6) n)

def Proof.encode (p : Proof F n) : Vector F (proofWidth n) :=
  toElements (M := ProofFields n) (p.auxiliary, Vector.ofFn fun i => messageFields (p.messages i))

def Proof.decode (v : Vector F (proofWidth n)) : Proof F n :=
  let x := fromElements (M := ProofFields n) v
  ⟨x.1, fun i => fromMessageFields x.2[i.val]⟩

/-- Recovery holds on every prover response, independently of acceptance. -/
theorem Proof.roundtrip (p : Proof F n) : Proof.decode p.encode = p := by
  cases p
  simp only [Proof.decode, Proof.encode, ProvableType.fromElements_toElements, Vector.getElem_ofFn,
    Fin.eta, message_roundtrip]

/-- Tuple compression, batching and the sequential Sumcheck coins. -/
def tapeWidth (w n : Nat) := (w + 1) + ((n + 1) + n)

abbrev TapeFields (w n : Nat) :=
  ProvablePair (fields (w + 1)) (ProvablePair (fields (n + 1)) (fields n))

def Tape.encode (t : Tape F w n) : Vector F (tapeWidth w n) :=
  toElements (M := TapeFields w n) (Vector.ofFn t.tuple, Vector.ofFn t.batch, Vector.ofFn t.coins)

def Tape.decode (v : Vector F (tapeWidth w n)) : Tape F w n :=
  let x := fromElements (M := TapeFields w n) v
  ⟨fun i => x.1[i.val], fun i => x.2.1[i.val], fun i => x.2.2[i.val]⟩

omit [FiniteField F] in
theorem Tape.roundtrip (t : Tape F w n) : Tape.decode t.encode = t := by
  cases t
  simp only [Tape.decode, Tape.encode, ProvableType.fromElements_toElements, Vector.getElem_ofFn, Fin.eta]

end CleanArkLib.LogUp.Combined
