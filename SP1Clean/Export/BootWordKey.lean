module

public import SP1Clean.Export.BootWordOrder

/-! # Compact messages and unsigned ranks for hint words

Each coordinate of a word key fits in a single field element on the bounded
tape. The comparison word places the pointer above the word index. Both
encodings use the original limbs, and the ledger keeps all four value limbs
and the final-word flag unchanged.
-/

@[expose] public section

open Clean

namespace SP1Clean.Export.BootWordKey
open Semantics Semantics.HintQueue BootWordOrder

/-- Canonical address limbs and enough room to recover each coordinate from one field cell. -/
def Small (r : WordRecord SP1Field) : Prop :=
  (Address.Bounded r.pointer ∧ Address.toNat r.pointer < SP1Prime) ∧
  (Address.Bounded r.index ∧ Address.toNat r.index < SP1Prime)

/-- A linear expression in the three little-endian limbs. -/
def scalar (a : fields 3 SP1Field) : SP1Field :=
  a[0] + a[1] * 2^16 + a[2] * 2^32

theorem scalar_eq (a : fields 3 SP1Field) : scalar a = (Address.toNat a : SP1Field) := by
  simp only [scalar, Address.toNat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Seven cells suffice to carry the complete record on the comparison channel. -/
def compact (r : WordRecord SP1Field) : fields 7 SP1Field :=
  #v[scalar r.pointer, scalar r.index, r.value[0], r.value[1], r.value[2], r.value[3], r.isLast]

-- Decoding is only used to prove injectivity. The ledger computes the linear map above.
private def restore (v : fields 7 SP1Field) : WordRecord SP1Field :=
  ⟨Address.ofNat v[0].val, Address.ofNat v[1].val, #v[v[2], v[3], v[4], v[5]], v[6]⟩

private theorem restore_compact {r : WordRecord SP1Field} (h : Small r) : restore (compact r) = r := by
  have key (a : fields 3 SP1Field) (ok : Address.Bounded a ∧ Address.toNat a < SP1Prime) :
      Address.ofNat (p := SP1Prime) (scalar a).val = a := by
    rw [scalar_eq, ZMod.val_natCast_of_lt ok.2, Address.ofNat_toNat ok.1]
  have value : #v[r.value[0], r.value[1], r.value[2], r.value[3]] = r.value := by
    apply Vector.ext
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  change WordRecord.mk (Address.ofNat (scalar r.pointer).val) (Address.ofNat (scalar r.index).val)
    #v[r.value[0], r.value[1], r.value[2], r.value[3]] r.isLast = r
  rw [key _ h.1, key _ h.2, value]

/-- Equality of compact messages identifies every field in both source records. -/
theorem compact_inj {x y : WordRecord SP1Field} (hx : Small x) (hy : Small y)
    (eq : compact x = compact y) : x = y := by
  simpa only [restore_compact hx, restore_compact hy] using congrArg restore eq

/-- Compact messages of native words expose the two natural coordinates as field casts. -/
theorem compact_encode (ptr j : Nat) (bs : Bytes) (hp : ptr < 2^48) (hj : j < 2^48) :
    compact (WordRecord.encode (p := SP1Prime) ptr bs j) =
      let w := Word.ofBitVec64 (p := SP1Prime) (wordValue bs j)
      #v[(ptr : SP1Field), (j : SP1Field), w[0], w[1], w[2], w[3], if j+1 = wordCount bs then 1 else 0] := by
  have scalar_ofNat (n : Nat) (h : n < 2^48) : scalar (Address.ofNat n) = (n : SP1Field) := by
    rw [scalar_eq, Address.toNat_ofNat _ h]
  let w := Word.ofBitVec64 (p := SP1Prime) (wordValue bs j)
  exact congrArg₂ (fun u v : SP1Field =>
    #v[u, v, w[0], w[1], w[2], w[3], if j+1 = wordCount bs then 1 else 0])
    (scalar_ofNat ptr hp) (scalar_ofNat j hj)

/-- The tape cost bounds the last pointer and every per-buffer index, including
the mandatory padding word of an empty or aligned buffer. -/
theorem small_rows (xs : List Bytes) (fit : Gadgets.ByteChunks.cost xs < SP1Prime) :
    ∀ r ∈ BootWordOrder.rows xs, Small r := by
  intro r member
  rw [BootWordOrder.rows, List.mem_flatMap] at member
  obtain ⟨⟨bs, i⟩, node, words⟩ := member
  obtain ⟨j, index, rfl⟩ := List.mem_map.mp words
  have inside : i < xs.length := by simpa using List.snd_lt_of_mem_zipIdx node
  have mem : bs ∈ xs := List.mem_reverse.mp (List.fst_mem_of_mem_zipIdx node)
  have bytes : bs.length ≤ (xs.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem mem)
  have pos : j < wordCount bs := List.mem_range.mp index
  unfold wordCount at pos
  unfold Gadgets.ByteChunks.cost at fit
  have key (n : Nat) (h : n < SP1Prime) :
      Address.Bounded (Address.ofNat (p := SP1Prime) n) ∧
        Address.toNat (Address.ofNat (p := SP1Prime) n) < SP1Prime :=
    ⟨Address.bounded_ofNat _, by rwa [Address.toNat_ofNat _ (h.trans (by decide))]⟩
  exact ⟨key (i+1) (by omega), key j (by omega)⟩

/-- The two low limbs of each coordinate suffice under the field bound. -/
def rank (r : WordRecord SP1Field) : Word SP1Field :=
  #v[r.index[0], r.index[1], r.pointer[0], r.pointer[1]]

theorem rank_bounded {x : WordRecord SP1Field} (hx : Small x) : Word.isU64 (rank x) :=
  Word.isU64_of_cases (hx.2.1 0) (hx.2.1 1) (hx.1.1 0) (hx.1.1 1)

private theorem prime_lt : SP1Prime < 2^32 := by decide

/-- The pointer takes the high half of the unsigned comparison word. -/
theorem rank_toNat {x : WordRecord SP1Field} (hx : Small x) :
    Word.toNat (rank x) = Address.toNat x.index + Address.toNat x.pointer * 2^32 := by
  have low (a : fields 3 SP1Field) (h : Address.toNat a < SP1Prime) :
      Address.toNat a = a[0].val + a[1].val * 2^16 := by
    have bound := h.trans prime_lt
    unfold Address.toNat at bound ⊢
    omega
  change x.index[0].val + x.index[1].val * 2^16 + x.pointer[0].val * 2^32 +
    x.pointer[1].val * 2^48 = _
  rw [low _ hx.2.2, low _ hx.1.2]
  omega

/-- A single unsigned comparison enforces the native table order. -/
theorem rank_lt {x y : WordRecord SP1Field} (hx : Small x) (hy : Small y) :
    Word.toNat (rank x) < Word.toNat (rank y) ↔ BootWordOrder.follows x y := by
  rw [rank_toNat hx, rank_toNat hy, BootWordOrder.follows]
  have left := hx.2.2.trans prime_lt
  have right := hy.2.2.trans prime_lt
  omega

end SP1Clean.Export.BootWordKey
