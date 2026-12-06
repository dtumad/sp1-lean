import SP1Clean.Native.Operations.PrivateHintQueue
import SP1Clean.Math.WordEquality

/-! # Immutable source words from a private queue opening

The pointer and word position of each possible entry are static. The source
buffer determines its complete little-endian value, activity and final marker.
A mandatory padding word exists even for empty and aligned inputs.
-/

namespace SP1Clean.HostHintQueue.PrivateSource
open Circuit Gadgets Semantics Semantics.HintQueue Soundness.Target
private abbrev Fp := ZMod SP1Prime
variable {nodes bytes : Nat}

/-- For index `j > 0`, the preceding word must have eight actual bytes. -/
def wordActive {R : Type} [Zero R] [One R] (mask : Vector R bytes) : Nat → R
  | 0 => 1
  | j+1 => ByteBuffer.read mask (8 * j + 7)

/-- The eight zero-extended octets of a potential word. -/
def lanes {R : Type} [Zero R] (data : Vector R bytes) (j : Nat) : Vector R 8 :=
  Vector.ofFn fun s => ByteBuffer.read data (8 * j + s.val)

/-- Full native word at a public node and word position. Its payload fields and
final marker are expressions in the private opening. -/
def record {R : Type} [Zero R] [One R] [OfNat R 256] [Sub R] [Add R] [Mul R]
    (embed : Fp → R) (pointer j : Nat) (b : ByteBuffer.Input bytes R) : WordRecord R :=
  ⟨(Address.ofNat (p := SP1Prime) pointer).map embed, (Address.ofNat (p := SP1Prime) j).map embed,
    Word.ofBytes (lanes b.2 j), 1 - wordActive b.1 (j+1)⟩

private theorem wordActive_pack {bs : Bytes} (room : bs.length ≤ bytes) (j : Nat) :
    wordActive (ByteBuffer.pack (p := SP1Prime) bytes bs).1 j = if j < wordCount bs then 1 else 0 := by
  cases j with
  | zero => simp [wordActive, wordCount_pos]
  | succ j =>
    rw [wordActive, ByteBuffer.read_flag room]
    exact if_congr (by unfold wordCount; omega) rfl rfl

private theorem record_pack {bs : Bytes} (room : bs.length ≤ bytes) (pointer j : Nat) (live : j < wordCount bs) :
    record id pointer j (ByteBuffer.pack (p := SP1Prime) bytes bs) = WordRecord.encode pointer bs j := by
  have octets : lanes (ByteBuffer.pack (p := SP1Prime) bytes bs).2 j =
      (wordBytes bs j).map (fun b => (b.toNat : Fp)) := by
    ext k hk
    simp only [lanes, wordBytes, Vector.getElem_map, Vector.getElem_ofFn, ByteBuffer.read_byte room, Nat.mul_comm]
  have word : Word.ofBytes ((wordBytes bs j).map (fun b => (b.toNat : Fp))) = bitVecToWord (wordValue bs j) := by
    apply Word.eq_of_toBitVec64_eq (Word.ofBytes_isU64 _) (isU64_bitVecToWord _)
    rw [Word.toBitVec64_ofBytes, toBitVec64_bitVecToWord]
    rfl
  simp only [record, Vector.map_id_fun, id_eq, WordRecord.encode, octets, word, WordRecord.mk.injEq,
    true_and, wordActive_pack room]
  by_cases last : j+1 = wordCount bs
  · simp [last]
  · simp [last, show j+1 < wordCount bs by omega]

theorem Valid.buffer {q : Input nodes bytes Fp} (valid : Valid q) (i : Fin nodes) :
    (ByteBuffer.opened q.2[i]).length ≤ bytes ∧ q.2[i] = ByteBuffer.pack bytes (ByteBuffer.opened q.2[i]) := by
  obtain ⟨xs, room, eqn⟩ := valid.2 i
  rw [eqn, ByteBuffer.opened_pack (by decide) room]
  exact ⟨room,rfl⟩

/-- Only an occupied node and live encodable word can answer a query. -/
def eligible {R : Type} [Zero R] [One R] [Mul R] (q : Input nodes bytes R) (i : Fin nodes) (j : Nat) : R :=
  if j < 2^48 then q.1[i] * wordActive q.2[i].1 j else 0

private theorem eligible_iff {q : Input nodes bytes Fp} (valid : Valid q) (i : Fin nodes) (j : Nat) :
    eligible q i j = 1 ↔ i.val < (hints q).length ∧ j < wordCount (ByteBuffer.opened q.2[i]) ∧ j < 2^48 := by
  obtain ⟨bound, buf⟩ := valid.buffer i
  unfold eligible
  conv_lhs => rw [(flags valid).2 i, buf, wordActive_pack bound]
  by_cases hn : i.val < (hints q).length <;> by_cases hw : j < wordCount (ByteBuffer.opened q.2[i]) <;>
    by_cases addr : j < 2^48 <;> simp only [hn, hw, addr, ↓reduceIte, mul_one, mul_zero,
      zero_ne_one, and_true, and_false, eq_self]

/-- The exact native messages the private source can publish. -/
def Contains (q : Input nodes bytes Fp) (r : WordRecord Fp) : Prop :=
  ∃ (i : Fin nodes) (j : Fin (bytes / 8 + 1)), eligible q i j.val = 1 ∧
    record id (i.val + 1) j.val q.2[i] = r

/-- For any valid field opening, membership is exactly the original source-table
predicate on its decoded queue, at every index and for all payload values. -/
theorem contains_table_iff {q : Input nodes bytes Fp} (valid : Valid q) (short : (hints q).length < 2^48)
    (r : WordRecord Fp) : Contains q r ↔ (sourceWordTable (hints q)).Spec r := by
  rw [sourceWordTable_spec, and_iff_right short]
  constructor
  · rintro ⟨i,j,eligible',eqn⟩
    obtain ⟨occupied,inside,small⟩ := (eligible_iff valid i j.val).mp eligible'
    have inStore : i.val < (ofList (hints q)).1.size := by rwa [ofList_size]
    have actual := node_bytes i occupied
    refine ⟨⟨i.val,inStore⟩, ⟨j.val, lt_min (actual ▸ inside) small⟩, ?_⟩
    change WordRecord.encode (i.val + 1) _ j.val = r
    rw [actual]
    calc _ = record id (i.val + 1) j.val (ByteBuffer.pack bytes (ByteBuffer.opened q.2[i])) :=
              (record_pack (valid.buffer i).1 _ _ inside).symm
         _ = _ := (congrArg (record id (i.val + 1) j.val) (valid.buffer i).2.symm).trans eqn
  · rintro ⟨node,j,eqn⟩
    have occupied : node.val < (hints q).length := by simpa only [ofList_size] using node.isLt
    let i : Fin nodes := ⟨node.val, occupied.trans_le (flags valid).1⟩
    have actual := node_bytes (q := q) i occupied
    have inside : j.val < wordCount (ByteBuffer.opened q.2[i]) := actual ▸ (lt_of_lt_of_le j.isLt (Nat.min_le_left _ _))
    have room := (valid.buffer i).1
    have slot : j.val < bytes / 8 + 1 := by unfold wordCount at inside; omega
    refine ⟨i,⟨j.val,slot⟩, (eligible_iff valid i j.val).mpr ⟨occupied,inside,j.isLt.trans_le (Nat.min_le_right _ _)⟩, ?_⟩
    rw [(valid.buffer i).2, record_pack room _ _ inside, ← actual]
    exact eqn

/-- Use the installed source provider's original overflow rule. Its normal native
node and byte limits imply the bound on the actual queue, independent of padding. -/
theorem contains_inventory_iff {q : Input nodes bytes Fp} (valid : Valid q)
    (fits : (hints q).length + ((hints q).map List.length).sum < 2^48) (r : WordRecord Fp) :
    Contains q r ↔ (sourceWordInventory (hints q)).Spec r := by
  rw [sourceWordInventory, ite_eq_left fits]
  exact contains_table_iff valid (by omega) r

/-- An accepted private source word binds to the same immutable store that HINT_READ uses. -/
theorem contains_binds {q : Input nodes bytes Fp} (valid : Valid q) (short : (hints q).length < 2^48)
    {r : WordRecord Fp} (mem : Contains q r) : r.Valid ∧ r.Binds (ofList (hints q)).1 :=
  sourceWordTable_sound _ _ ((contains_table_iff valid short r).mp mem)

end SP1Clean.HostHintQueue.PrivateSource
