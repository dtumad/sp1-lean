module

public import SP1Clean.Math.Word

/-! # Little-endian bytes and field words

The memory bus uses four 16-bit limbs while Sail memory stores eight-bit bytes. These lemmas
identify their two encodings without depending on a memory model or an instruction chip.
-/

@[expose] public section

namespace SP1Clean.Word

/-- Pack eight field-valued bytes into four little-endian limbs. -/
def ofBytes {R : Type} [OfNat R 256] [Add R] [Mul R] (bytes : Vector R 8) : Word R :=
  #v[bytes[0] + (256 : R) * bytes[1], bytes[2] + (256 : R) * bytes[3],
    bytes[4] + (256 : R) * bytes[5], bytes[6] + (256 : R) * bytes[7]]

/-- Sail's little-endian 64-bit interpretation of eight bytes. -/
def bytesValue (bytes : Vector (BitVec 8) 8) : BitVec 64 :=
  bytes[7] ++ bytes[6] ++ bytes[5] ++ bytes[4] ++ bytes[3] ++ bytes[2] ++ bytes[1] ++ bytes[0]

/-- Byte `i` occupies bits `[8*i, 8*i+8)` of the assembled cell. -/
theorem bytesValue_extract (bytes : Vector (BitVec 8) 8) (i : Fin 8) :
    (bytesValue bytes).extractLsb' (8 * i.val) 8 = bytes[i] := by
  fin_cases i <;> simp only [bytesValue]
  all_goals
    repeat rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    try rw [BitVec.extractLsb'_append_eq_right]
    simp

/-- Little-endian bytes of a complete word to install. -/
def toBytes (word : BitVec 64) : Vector (BitVec 8) 8 :=
  Vector.ofFn fun i => word.extractLsb' (8 * i.val) 8

/-- Decoding the eight little-endian bytes of a word recovers the original word. -/
theorem bytesValue_toBytes (word : BitVec 64) : bytesValue (toBytes word) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  let i : Fin 8 := ⟨n / 8, by omega⟩
  have h := congrArg (fun b : BitVec 8 => b.getLsbD (n % 8)) (bytesValue_extract (toBytes word) i)
  have small : n % 8 < 8 := Nat.mod_lt _ (by decide)
  simpa only [toBytes, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb',
    small, decide_true, Bool.true_and, show 8 * i.val + n % 8 = n by dsimp [i]; omega] using h

/-- Equality of all eight byte slices determines a 64-bit word. -/
theorem eq_of_extract_bytes {x y : BitVec 64}
    (same : ∀ i : Fin 8, x.extractLsb' (8 * i.val) 8 = y.extractLsb' (8 * i.val) 8) :
    x = y := by
  apply Function.LeftInverse.injective bytesValue_toBytes
  exact congrArg Vector.ofFn (funext same)

/-- A byte of a word is the corresponding little-endian slice. -/
theorem getElem_toBytes (word : BitVec 64) (index : Fin 8) :
    (toBytes word)[index] = word.extractLsb' (8 * index.val) 8 := by
  rw [toBytes, Fin.getElem_fin, Vector.getElem_ofFn]

/-- Packing and unpacking a byte vector preserves every lane. -/
theorem toBytes_bytesValue (bytes : Vector (BitVec 8) 8) : toBytes (bytesValue bytes) = bytes := by
  apply Vector.ext
  intro i hi
  exact (getElem_toBytes _ ⟨i, hi⟩).trans (bytesValue_extract _ _)

/-- Two byte vectors with the same packed value agree on all eight lanes. -/
theorem bytesValue_injective : Function.Injective bytesValue :=
  Function.LeftInverse.injective toBytes_bytesValue

/-- Read a packed word back into its original bytes. -/
theorem eq_toBytes_of_bytesValue_eq {bytes : Vector (BitVec 8) 8} {word : BitVec 64}
    (packed : bytesValue bytes = word) : bytes = toBytes word :=
  bytesValue_injective (packed.trans (bytesValue_toBytes word).symm)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

private theorem pair_val (low high : BitVec 8) :
    ((low.toNat : ZMod p) + 256 * (high.toNat : ZMod p)).val = low.toNat + 256 * high.toNat := by
  have bound : low.toNat + 256 * high.toNat < p := by
    have := low.isLt; have := high.isLt; have := Fact.out (p := 2 ^ 17 < p); omega
  rw [show (256 : ZMod p) = ((256 : ℕ) : ZMod p) from rfl,
    ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt bound]

private theorem pair_lt (low high : BitVec 8) :
    ((low.toNat : ZMod p) + 256 * (high.toNat : ZMod p)).val < 2 ^ 16 := by
  rw [pair_val]
  have := low.isLt; have := high.isLt; omega

/-- Genuine bytes always produce a genuine four-limb word. -/
theorem ofBytes_isU64 (bytes : Vector (BitVec 8) 8) :
    isU64 (ofBytes (bytes.map fun byte => (byte.toNat : ZMod p))) := by
  apply isU64_of_cases <;>
    simp only [ofBytes, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, Vector.getElem_map]
  all_goals exact pair_lt _ _

private theorem append_byte_toNat {n : ℕ} (high : BitVec n) (low : BitVec 8) :
    (high ++ low).toNat = high.toNat * 256 + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

/-- Field-limb packing and Sail byte concatenation denote exactly the same 64-bit word. -/
theorem toBitVec64_ofBytes (bytes : Vector (BitVec 8) 8) :
    toBitVec64 (ofBytes (bytes.map fun byte => (byte.toNat : ZMod p))) = bytesValue bytes := by
  apply BitVec.eq_of_toNat_eq
  rw [toBitVec64_toNat (ofBytes_isU64 bytes)]
  simp only [toNat, ofBytes, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, Vector.getElem_map, pair_val, bytesValue, append_byte_toNat]
  omega

omit [Fact (2 ^ 17 < p)] in
/-- Converting bounded field elements to bytes and back preserves every entry. -/
theorem encode_byteFields (bytes : Vector (ZMod p) 8)
    (bounded : ∀ i : Fin 8, bytes[i].val < 256) :
    (bytes.map fun byte => BitVec.ofNat 8 byte.val).map
      (fun byte => (byte.toNat : ZMod p)) = bytes := by
  ext index bound
  simp only [Vector.getElem_map, BitVec.toNat_ofNat]
  have small : bytes[index].val < 2 ^ 8 := bounded ⟨index, bound⟩
  rw [Nat.mod_eq_of_lt small, ZMod.natCast_zmod_val]

/-- Eight bounded field elements pack into four bounded limbs. -/
theorem ofByteFields_isU64 (bytes : Vector (ZMod p) 8)
    (bounded : ∀ i : Fin 8, bytes[i].val < 256) :
    isU64 (ofBytes bytes) := by
  simpa only [encode_byteFields bytes bounded] using
    ofBytes_isU64 (p := p) (bytes.map fun byte => BitVec.ofNat 8 byte.val)

/-- Canonical field-valued bytes have the same little-endian interpretation as Sail bytes. -/
theorem toBitVec64_ofByteFields (bytes : Vector (ZMod p) 8)
    (bounded : ∀ index : Fin 8, bytes[index].val < 256) :
    toBitVec64 (ofBytes bytes) =
      bytesValue (bytes.map fun byte => BitVec.ofNat 8 byte.val) := by
  rw [← toBitVec64_ofBytes (p := p), encode_byteFields bytes bounded]

/-- Extracting a byte from packed field elements reads the original position. -/
theorem extract_ofByteFields (bytes : Vector (ZMod p) 8)
    (bounded : ∀ i : Fin 8, bytes[i].val < 256) (i : Fin 8) :
    (toBitVec64 (ofBytes bytes)).extractLsb' (8 * i.val) 8 = BitVec.ofNat 8 bytes[i].val := by
  rw [toBitVec64_ofByteFields bytes bounded, bytesValue_extract _ i]
  simp only [Fin.getElem_fin, Vector.getElem_map]

end SP1Clean.Word
