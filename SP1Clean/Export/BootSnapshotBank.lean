module

public import SP1Clean.Export.BootSnapshotKey
public import SP1Clean.Export.BootWordScan
public import ToClean.Air.OrderedProvider

/-! # Recover the outgoing hint bank from aligned word candidates

The outgoing queue is already in tape order. The channel compares the
ordinal of each active word along with its eight-field payload. This is
sensitive to order and repetition, without assuming distinct buffers.
-/

public section

open Clean

namespace SP1Clean.Export.BootSnapshotBank
open Air.Flat Circuit Gadgets Semantics Semantics.HintQueue BootSnapshotOrder BootSnapshotKey

variable {m n : Nat}

/-- Rank plus the two flags, the word index, the byte length and four value limbs. -/
@[expose] def channel : Channel SP1Field (ProvablePair field (fields 8)) where
  name := "sp1.boot.target_queue"
  Guarantees _ _ := True

/-- The chunk's unpadded length replaces the incoming reverse pointer. -/
@[expose] def message {R : Type} [OfNat R 256] [Mul R] [Add R] (f : ChunkRows.Frame R) : fields 8 R :=
  let w := Word.ofBytes f.bytes
  #v[f.first, f.last, f.index, f.length, w[0], w[1], w[2], w[3]]

private theorem sequence_eq (xs : List Bytes) (fit : ByteChunks.cost xs < SP1Prime) :
    ChunkRows.sequence (p := SP1Prime) message xs = (rows xs).map compact := by
  induction xs with
  | nil => simp [ChunkRows.sequence, rows]
  | cons bs xs ih =>
    simp only [ByteChunks.cost, List.length_cons, List.map_cons, List.sum_cons] at fit
    rw [ChunkRows.sequence, rows_cons, List.map_append, ih (by unfold ByteChunks.cost; omega),
      buffer, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    have bound : bs.length < SP1Prime := by omega
    have index : j < 2^48 := by
      have := List.mem_range.mp hj
      have small := bound.trans (by decide : SP1Prime < 2^48)
      omega
    rw [Function.comp_apply, compact_encode bs j index (bound.trans (by decide))]
    simp only [message, BootWordScan.value_eq]
    rfl

/-- An ordinal from the prefix sum and one candidate per byte slot. -/
@[expose] def source (x : ByteChunks.Input n SP1Field) :=
  ChunkRows.candidates message (ByteChunks.slots x)

private theorem source_spec (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) (small : n < SP1Prime) :
    let xs' := source (ByteChunks.pack n xs)
    PackedRows.Binary xs' ∧ PackedRows.selected xs' = (rows xs).map compact := by
  dsimp only [source]
  rw [ByteChunks.slots_pack room, ← sequence_eq xs (room.trans_lt small)]
  exact ChunkRows.candidates_spec _ _ _

/-- Inactive rows do not constrain the unused payloads. -/
@[expose] def keys (coord : fields 3 SP1Field → Prop) (bit : SP1Field) (r : Payload SP1Field) : Prop :=
  coord (r.index.map (bit * ·)) ∧ coord ((threeLow r.length).map (bit * ·)) ∧ bit * r.length[3] = 0

private theorem keys_off (r : Payload SP1Field) : keys BootWordCheck.coordinate 0 r := by
  have off (a : fields 3 SP1Field) : a.map ((0 : SP1Field) * ·) = Address.ofNat 0 := by
    rw [Address.ofNat_zero]
    ext i hi
    simp
  have zero : BootWordCheck.coordinate (Address.ofNat 0) :=
    (BootWordCheck.coordinate_iff _).mpr ⟨Address.bounded_ofNat _,
      by rw [Address.toNat_ofNat _ (by decide)]; decide⟩
  rw [keys, off, off]
  exact ⟨zero, zero, zero_mul _⟩

private theorem bounds_iff (b : PackedRows.Bank Payload m SP1Field) {k : Nat} (fit : k ≤ m)
    (tags : ∀ i : Fin m, b.1[i.val] = if i.val < k then 1 else 0) :
    (∀ i : Fin m, keys BootWordCheck.coordinate b.1[i.val] b.2[i.val]) ↔
      ∀ r ∈ PackedRows.selected (b.1.toList.zip b.2.toList), BootSnapshotOrder.Small r := by
  rw [TablePadding.prefix_eq _ fit tags, PackedRows.selected_prefix, List.forall_mem_iff_getElem]
  simp only [List.length_take, Vector.length_toList, Nat.min_eq_left fit, List.getElem_take,
    Vector.getElem_toList]
  have on (r : Payload SP1Field) : keys BootWordCheck.coordinate 1 r ↔ BootSnapshotOrder.Small r := by
    simp only [keys, one_mul, Vector.map_id', BootSnapshotKey.small_iff]
  constructor
  · intro ok i hi
    have key := ok ⟨i, hi.trans_le fit⟩
    rw [tags, ite_eq_left hi] at key
    exact (on _).mp key
  · intro ok i
    rw [tags i]
    split
    · exact (on _).mpr (ok _ ‹_›)
    · exact keys_off _

private theorem full_keys (xs ys : List (Payload SP1Field)) (left : ∀ x ∈ xs, BootSnapshotOrder.Small x)
    (right : ∀ y ∈ ys, BootSnapshotOrder.Small y) (eq : xs.map compact = ys.map compact) : xs = ys := by
  apply List.ext_getElem
  · simpa using congrArg List.length eq
  · intro i hi hj
    apply compact_inj (left _ (List.getElem_mem hi)) (right _ (List.getElem_mem hj))
    simpa [hi, hj] using congrArg (fun l => l[i]?) eq

/-- Padding, bounded coordinates and a fixed-length channel. -/
@[expose] def Valid (coord : fields 3 SP1Field → Prop) (x : ByteChunks.Input n SP1Field)
    (flags : Vector SP1Field m) (b : PackedRows.Bank Payload m SP1Field) : Prop :=
  TablePadding.Equations (flags, b.1) ∧
    (∀ i : Fin m, keys coord b.1[i.val] b.2[i.val]) ∧
    LogUpBalanced (PackedRows.ledger channel (source x) (PackedRows.project compact b))

theorem ledger_fits (x : ByteChunks.Input n SP1Field) (b : PackedRows.Bank Payload m SP1Field)
    (small : n + m < SP1Prime) :
    (source x).length + (PackedRows.project compact b).length < ringChar SP1Field := by
  rw [ZMod.ringChar_zmod_n, source, ChunkRows.candidates_length]
  simpa [ByteChunks.slots, PackedRows.project] using small

theorem valid_iff (xs : List Bytes) (room : ByteChunks.cost xs ≤ n) (small : n + m < SP1Prime)
    (flags : Vector SP1Field m) (b : PackedRows.Bank Payload m SP1Field) :
    Valid BootWordCheck.coordinate (ByteChunks.pack n xs) flags b ↔
      PackedRows.Canonical (rows xs) flags b := by
  have nfit : n < SP1Prime := (Nat.le_add_right _ _).trans_lt small
  have records := small_rows xs (room.trans_lt nfit)
  obtain ⟨bits, exactRows⟩ := source_spec xs room nfit
  rw [Valid, PackedRows.canonical_spec]
  apply and_congr_right
  intro padding
  obtain ⟨k, fit, tags, _, _⟩ := (TablePadding.equations_spec _).mp padding
  have projected : PackedRows.Binary (PackedRows.project compact b) := by
    simpa only [PackedRows.project, Vector.toList_map] using
      PackedRows.tags_binary b.1 (b.2.map compact) tags
  rw [bounds_iff b fit tags, PackedRows.ledger_iff channel _ _ bits projected
    (ledger_fits _ b small), exactRows, PackedRows.selected_project]
  constructor
  · exact fun ⟨ok, eq⟩ => full_keys _ _ ok records eq.symm
  · intro same
    rw [same]
    exact ⟨records, rfl⟩

end SP1Clean.Export.BootSnapshotBank
