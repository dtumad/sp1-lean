module

public import SP1Clean.Semantics.Memory.MemoryIntervals
public import SP1Clean.Math.WordEncoding
public import ToClean.Circuit.StaticTable
public import Clean.Utils.Tactics.ProvableStructDeriving

/-! # Concrete field rows for the native initial-memory lookup

The interval table is fixed by the sparse image. Its endpoints use full four-limb words so the
exclusive endpoint `2^48` is representable without field or address truncation. The static-table
predicate is literal membership in these encoded rows; its semantic consequences are proved here.
-/

@[expose] public section

open Clean

namespace SP1Clean.Semantics

open SP1Clean.Semantics

/-- The complete field payload of one constant-byte interval. -/
structure MemoryIntervalRow (F : Type) where
  lower : Word F
  upper : Word F
  value : F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas MemoryIntervalRow

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- Canonical four-limb encoding of both endpoints and one byte value. -/
def MemoryInterval.encode (interval : MemoryInterval) : MemoryIntervalRow (ZMod p) where
  lower := Word.ofBitVec64 (BitVec.ofNat 64 interval.lower)
  upper := Word.ofBitVec64 (BitVec.ofNat 64 interval.upper)
  value := interval.value.toNat

/-- Natural-address encoding agrees with the word's unsigned semantic value. -/
theorem endpoint_toNat (address : ℕ) (bound : address < 2 ^ 64) :
    Word.toNat (Word.ofBitVec64 (p := p) (BitVec.ofNat 64 address)) = address := by
  rw [← Word.toBitVec64_toNat (Word.isU64_ofBitVec64 _), Word.toBitVec64_ofBitVec64,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

/-- Endpoint encoding is exact throughout the supported word range. -/
theorem MemoryInterval.encode_endpoints (interval : MemoryInterval)
    (lowerBound : interval.lower < 2 ^ 64) (upperBound : interval.upper < 2 ^ 64) :
    Word.toNat (interval.encode (p := p)).lower = interval.lower ∧
      Word.toNat (interval.encode (p := p)).upper = interval.upper :=
  ⟨endpoint_toNat _ lowerBound, endpoint_toNat _ upperBound⟩

/-- A concrete fixed lookup instance; its size is bounded by the sparse image's size. -/
@[irreducible] def ByteMemory.fixedTable (memory : ByteMemory) (limit : ℕ) :
    StaticTable (ZMod p) MemoryIntervalRow :=
  StaticTable.ofRows "sp1.native.initial_memory" ((memory.intervals limit).map MemoryInterval.encode)

omit [Fact (2 ^ 17 < p)] in
/-- The fixed lookup has exactly one row per maximal constant-byte run. -/
theorem ByteMemory.fixedTable_length (memory : ByteMemory) (limit : ℕ) :
    (memory.fixedTable (p := p) limit).length = (memory.intervals limit).length := by
  simp only [fixedTable, StaticTable.ofRows, List.length_map]

omit [Fact (2 ^ 17 < p)] in
/-- The semantic address domain bounds the interval inventory independently of update history. -/
theorem ByteMemory.fixedTable_length_le (memory : ByteMemory) (limit : ℕ) :
    (memory.fixedTable (p := p) limit).length ≤ 2 * limit + 1 := by
  rw [fixedTable_length]
  have runs := memory.intervals_length_le limit
  have support := memory.supportBelow_card_le_limit limit
  omega

omit [Fact (2 ^ 17 < p)] in
theorem ByteMemory.fixedTable_spec (memory : ByteMemory) (limit : ℕ)
    (row : MemoryIntervalRow (ZMod p)) :
    (memory.fixedTable limit).Spec row ↔
      ∃ interval ∈ memory.intervals limit, interval.encode = row := by
  simpa only [fixedTable, StaticTable.ofRows] using
    (List.mem_map : row ∈ (memory.intervals limit).map MemoryInterval.encode ↔ _)

/-- Fixed-table membership establishes endpoint ranges and the original interval, with no
prover-selected interpretation of the lookup predicate. -/
theorem ByteMemory.fixedTable_sound (memory : ByteMemory) (limit : ℕ) (limitBound : limit < 2 ^ 64)
    (row : MemoryIntervalRow (ZMod p)) (member : (memory.fixedTable limit).Spec row) :
    Word.isU64 row.lower ∧ Word.isU64 row.upper ∧
      ∃ interval ∈ memory.intervals limit,
        Word.toNat row.lower = interval.lower ∧ Word.toNat row.upper = interval.upper ∧
          row.value = (interval.value.toNat : ZMod p) := by
  obtain ⟨interval, intervalMem, rfl⟩ := (memory.fixedTable_spec limit row).mp member
  have bounds := memory.intervals_bounds limit interval intervalMem
  exact ⟨Word.isU64_ofBitVec64 _, Word.isU64_ofBitVec64 _, interval, intervalMem,
    endpoint_toNat _ (by omega), endpoint_toNat _ (by omega), rfl⟩

/-- The field-level lookup and integer interval comparisons imply the semantic byte value. -/
theorem ByteMemory.fixedTable_read (memory : ByteMemory) (limit : ℕ) (limitBound : limit < 2 ^ 64)
    (row : MemoryIntervalRow (ZMod p)) (member : (memory.fixedTable limit).Spec row)
    (query : ℕ) (inside : Word.toNat row.lower ≤ query ∧ query < Word.toNat row.upper) :
    query < limit ∧ row.value = (memory.read query).toNat := by
  obtain ⟨_, _, interval, intervalMem, lowerEq, upperEq, valueEq⟩ :=
    memory.fixedTable_sound limit limitBound row member
  rw [lowerEq, upperEq] at inside
  have semantic := memory.intervals_sound limit interval intervalMem query inside
  exact ⟨semantic.1, by rw [semantic.2]; exact valueEq⟩

end SP1Clean.Semantics
