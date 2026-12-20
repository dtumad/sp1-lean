module

public import SP1Clean.Semantics.Memory.MemorySnapshot
public import SP1Clean.Math.WordEncoding
public import ToClean.Circuit.StaticTable

/-! # Fixed register rows from a finite source snapshot

The lookup binds the index and all four value limbs together. Its 32 rows are computed from the
supplied snapshot, independently of prover data or the instruction trace.
-/

@[expose] public section

open Clean

namespace SP1Clean.Semantics

open SP1Clean.Semantics

structure RegisterSnapshotRow (F : Type) where
  index : F
  value : Word F
deriving ProvableStruct, DecidableEq
provable_struct_eval_lemmas RegisterSnapshotRow

namespace MemorySnapshot

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

def registerRow (snapshot : MemorySnapshot) (index : BitVec 5) : RegisterSnapshotRow (ZMod p) :=
  ⟨index.toNat, Word.ofBitVec64 (snapshot.read (.reg index))⟩

@[irreducible] def registerTable (snapshot : MemorySnapshot) : StaticTable (ZMod p) RegisterSnapshotRow :=
  StaticTable.ofRows "sp1.native.source_registers"
    (List.ofFn fun index : Fin 32 => snapshot.registerRow (BitVec.ofNat 5 index.val))

omit [Fact (2 ^ 17 < p)] in
@[simp] theorem registerTable_length (snapshot : MemorySnapshot) :
    (snapshot.registerTable (p := p)).length = 32 := by
  simp only [registerTable, StaticTable.ofRows, List.length_ofFn]

omit [Fact (2 ^ 17 < p)] in
theorem registerTable_spec (snapshot : MemorySnapshot) (row : RegisterSnapshotRow (ZMod p)) :
    snapshot.registerTable.Spec row ↔ ∃ index, snapshot.registerRow index = row := by
  rw [registerTable]
  change row ∈ List.ofFn _ ↔ _
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨index, equal⟩
    exact ⟨BitVec.ofNat 5 index.val, equal⟩
  · rintro ⟨index, rfl⟩
    exact ⟨⟨index.toNat, index.isLt⟩, by simp⟩

theorem registerRow_index (snapshot : MemorySnapshot) (index : BitVec 5) :
    (snapshot.registerRow (p := p) index).index.val = index.toNat := by
  exact ZMod.val_natCast_of_lt (by have := index.isLt; have := Fact.out (p := 2 ^ 17 < p); omega)

/-- Static membership authenticates the full value at the row's decoded index. -/
theorem registerTable_sound (snapshot : MemorySnapshot) (row : RegisterSnapshotRow (ZMod p))
    (member : snapshot.registerTable.Spec row) :
    row.index.val < 32 ∧ Word.isU64 row.value ∧
      Word.toBitVec64 row.value = snapshot.read (.reg (BitVec.ofNat 5 row.index.val)) := by
  obtain ⟨index, rfl⟩ := (snapshot.registerTable_spec row).mp member
  rw [snapshot.registerRow_index]
  exact ⟨index.isLt, Word.isU64_ofBitVec64 _, by simp [registerRow, Word.toBitVec64_ofBitVec64]⟩

end MemorySnapshot

end SP1Clean.Semantics
