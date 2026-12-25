module

public import SP1Clean.Math.ByteWord
public import SP1Clean.Semantics.Memory.Memory

/-! # Sparse byte memory at the memory bus's word granularity

`readWord` reads a little-endian word with sparse memory's zero defaults.
The comparison with a realized Sail state lives in `Semantics.Memory.SailMemory`.
-/

@[expose] public section

namespace SP1Clean.Semantics.ByteMemory

/-- The eight bytes starting at a natural address, with the sparse memory's zero defaults. -/
def wordBytes (memory : ByteMemory) (address : ℕ) : Vector (BitVec 8) 8 :=
  Vector.ofFn fun index => memory.read (address + index.val)

/-- The memory bus's little-endian 64-bit value, computed from sparse storage. -/
def readWord (memory : ByteMemory) (address : ℕ) : BitVec 64 :=
  Word.bytesValue (memory.wordBytes address)

/-- Each byte of a sparse word is the corresponding memory read. -/
theorem readWord_byte (memory : ByteMemory) (address : ℕ) (index : Fin 8) :
    (memory.readWord address).extractLsb' (8 * index.val) 8 = memory.read (address + index.val) := by
  simp only [readWord, Word.bytesValue_extract, wordBytes, Fin.getElem_fin, Vector.getElem_ofFn]

end SP1Clean.Semantics.ByteMemory
