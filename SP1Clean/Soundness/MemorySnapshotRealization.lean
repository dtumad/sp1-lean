module

import SP1Clean.Soundness.Grounding.MemoryCell
public import SP1Clean.Semantics.Memory.MemorySnapshot
public import SP1Clean.Semantics.Memory.SailMemory

/-! # Reconstructing the complete Sail RAM map from aligned word observations -/

public section

namespace SP1Clean.Soundness.MemorySnapshotRealization
open SP1Clean.Semantics

/-- Observing the right complete word at every bounded native location realizes the snapshot. -/
theorem realizes_of_observations (snapshot : MemorySnapshot) (state : SailState)
    (observed : ∀ loc, loc.busAddress < 2 ^ 48 →
      locContent state loc = some (snapshot.read loc)) : snapshot.Realizes state := by
  refine ⟨fun index => observed (.reg index) (by
    change index.toNat < 2 ^ 48
    have := index.isLt
    omega), ?_⟩
  intro address bound
  let cell : RamCell := BitVec.ofNat 61 (address / 8)
  have cellNat : cell.toNat = address / 8 := Nat.mod_eq_of_lt (by omega)
  have word := observed (.ram cell) (by simp only [MemLoc.busAddress, cellNat]; omega)
  have byte := byte_of_ramWord64?_eq_some word ⟨address % 8, Nat.mod_lt _ (by decide)⟩
  have packed (word : BitVec 64) (index : Fin 8) :
      (wordBytes word)[index] = word.extractLsb' (8 * index.val) 8 := by
    fin_cases index <;> rfl
  rw [packed, MemorySnapshot.read, ByteMemory.readWord_byte, RamCell.baseAddr_toNat, cellNat,
    show address / 8 * 8 + address % 8 = address by omega] at byte
  exact byte

/-- A realized finite snapshot together with the out-of-window frame determines the full Sail RAM map. -/
theorem memory_eq_of_realizes (snapshot : MemorySnapshot) (state : SailState)
    (realizes : snapshot.Realizes state)
    (outside : ∀ address, 2 ^ 48 ≤ address → state.mem.get? address = none) :
    state.mem = snapshot.memory.toSailMemory (2 ^ 48) := by
  apply Std.ExtHashMap.ext_getElem?
  intro address
  change state.mem.get? address = (snapshot.memory.toSailMemory (2 ^ 48)).get? address
  rw [ByteMemory.toSailMemory_get?]
  split
  next bound => exact realizes.2 address bound
  next unbounded => exact outside address (by omega)

end SP1Clean.Soundness.MemorySnapshotRealization
