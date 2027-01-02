module

public import SP1Clean.Math.StockPoseidon2
public import CompPoly.Univariate.NTT.KoalaBear
public import CompPoly.Univariate.NTT.Evaluation
public import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed

/-! # SP1's stacked BaseFold commitment

Columns are coefficient arrays over KoalaBear. The stock encoder zero-extends each column,
evaluates it on the two-adic domain and presents the rows in bit-reversed order. The leaf
hash consumes one evaluation from every column before the binary tree compresses the rows.
The final compression authenticates the encoded height and number of columns.
-/

@[expose] public section

namespace SP1Clean.StockBasefold

open CompPoly.CPolynomial.NTT

/-- Coefficient and evaluation field for the Core preprocessing code. -/
abbrev F := KoalaBear.Field

/-- Eight KoalaBear elements transmitted for each commitment digest. -/
abbrev Digest := Vector F 8

/-- First eight coordinates of the KoalaBear permutation. -/
def low (state : Vector F 16) : Digest :=
  Vector.ofFn fun i => state[i.val]'(by have := i.isLt; omega)

/-- SP1's padding-free rate-eight sponge. A short final block leaves the remaining
coordinates of the preceding permutation untouched. An empty transcript has zero digest. -/
def hash (input : Array F) : Digest := Id.run do
  let mut state := Vector.replicate 16 (0 : F)
  for block in [:((input.size + 7) / 8)] do
    let start := 8 * block
    for i in [:min 8 (input.size - start)] do
      state := state.setIfInBounds i (input.getD (start + i) 0)
    state := StockPoseidon2.permute state
  return low state

/-- Compress the ordered pair of width-eight digests. -/
def compress (left right : Digest) : Digest :=
  low (StockPoseidon2.permute (left ++ right))

/-- The natural-order codeword. CompPoly's radix-two NTT reads missing coefficients as zero. -/
def encode (d : Domain F) (coefficients : Array F) : Array F :=
  Forward.forwardImpl d coefficients

/-- Each stored evaluation is the mathematical forward transform at the released root. -/
theorem encode_eq_evaluations (d : Domain F) (coefficients : Array F) :
    encode d coefficients = Array.ofFn (Forward.nttAt d coefficients) :=
  Forward.forwardImpl_correct d coefficients

/-- Read a single bit-reversed codeword symbol directly from its coefficients. -/
def symbol (d : Domain F) (coefficients : Array F) (index : Nat) : F :=
  let k : d.Idx := ⟨Transform.bitRevNat d.logN index, Transform.bitRevNat_lt ..⟩
  CompPoly.CPolynomial.Raw.evalHorner (d.node k) coefficients

/-- Horner evaluation checks the same symbol as the complete encoded column. -/
theorem symbol_eq_encoded (d : Domain F) (coefficients : CompPoly.CPolynomial.Raw F)
    (fits : coefficients.toPoly.natDegree < d.n) (index : Nat) :
    symbol d coefficients index = (encode d coefficients).getD (Transform.bitRevNat d.logN index) 0 := by
  rw [symbol, CompPoly.CPolynomial.Raw.evalHorner_eq_eval]
  exact (Forward.forwardImpl_eval_node_eq d coefficients fits _).symm

/-- The released binary compression is independent of node height and horizontal index. -/
def nodeHash (_height _index : Nat) : Digest → Digest → Digest := compress

/-- Compute a root without materializing VCVio's full tree. The node index is horizontal
at the given depth; its children have indices 2i and 2i+1. -/
def rootFold (leaf : Nat → Digest) : Nat → Nat → Digest
  | 0, i => leaf i
  | depth + 1, i => compress (rootFold leaf depth (2 * i)) (rootFold leaf depth (2*i + 1))

/-- The streaming commitment computes exactly VCVio's addressed Merkle root. -/
theorem rootFold_eq_root (leaf : Nat → Digest) (depth i : Nat) :
    rootFold leaf depth i = PerfectMerkleTree.merkleRoot leaf nodeHash depth i := by
  induction depth generalizing i with
  | zero => rfl
  | succ depth ih => rw [rootFold, PerfectMerkleTree.merkleRoot_succ, nodeHash, ih, ih]

/-- Bit-reversed row of the encoded matrices, absorbed from left to right. -/
def leafDigest (logHeight : Nat) (codewords : Array (Array F)) (i : Nat) : Digest :=
  let j := Transform.bitRevNat logHeight i
  hash (codewords.map fun col => col.getD j 0)

/-- Binary tree of padded, bit-reversed codewords with the released dimension hash. -/
def commit (d : Domain F) (columns : Array (Array F)) : Digest :=
  let codewords := columns.map (encode d)
  compress (rootFold (leafDigest d.logN codewords) d.logN 0) (hash #[(d.logN : F), (columns.size : F)])

/-- VCVio's honest opening of any in-domain row recovers the same tagged commitment. -/
theorem commit_authPath (d : Domain F) (columns : Array (Array F)) (i : d.Idx) :
    let leaf := leafDigest d.logN (columns.map (encode d))
    let siblings := PerfectMerkleTree.authPath leaf nodeHash i.val d.logN
    compress (PerfectMerkleTree.climb nodeHash i.val (leaf i.val) siblings)
      (hash #[(d.logN : F), (columns.size : F)]) = commit d columns := by
  dsimp only
  simp only [PerfectMerkleTree.climb_authPath, Nat.div_eq_of_lt (show i.val < 2 ^ d.logN from i.isLt),
    commit, rootFold_eq_root]

end SP1Clean.StockBasefold
