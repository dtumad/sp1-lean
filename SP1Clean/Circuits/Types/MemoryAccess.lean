module

public import Clean.Circuit.Provable
public import ToClean.Circuit.StructEvalLemmas
public import SP1Clean.Math.Word

/-! # Native MemoryAccess columns

These circuit value types are owned by the native library. Their field names mirror SP1's
Rust column structs.
-/

@[expose] public section

namespace SP1Clean.Circuits.Types

/-- Circuit columns for `MemoryAccessTimestamp`. -/
structure MemoryAccessTimestamp (F : Type) where
  /-- High 24 bits of the previous access timestamp. -/
  prev_high : F
  /-- Low 24 bits of the previous access timestamp. -/
  prev_low : F
  /-- Select low-part comparison when the high timestamp parts agree. -/
  compare_low : F
  /-- Low 16 bits of the selected timestamp difference minus one. -/
  diff_low_limb : F
  /-- High 8 bits of the selected timestamp difference minus one. -/
  diff_high_limb : F
deriving ProvableStruct
provable_struct_eval_lemmas MemoryAccessTimestamp

/-- Circuit columns for `MemoryAccessCols`. -/
structure MemoryAccessCols (F : Type) where
  /-- Word stored before this access. -/
  prev_value : (Word F)
  /-- Ordering witness for this access and its predecessor. -/
  access_timestamp : (MemoryAccessTimestamp F)
deriving ProvableStruct
provable_struct_eval_lemmas MemoryAccessCols

-- Temporary: field names mirror SP1's Rust column structs; rename them to lowerCamelCase
-- together with their consumers (#16).
attribute [nolint defsWithUnderscore]
  MemoryAccessTimestamp.prev_high
  MemoryAccessTimestamp.prev_low
  MemoryAccessTimestamp.compare_low
  MemoryAccessTimestamp.diff_low_limb
  MemoryAccessTimestamp.diff_high_limb
  MemoryAccessCols.prev_value
  MemoryAccessCols.access_timestamp

end SP1Clean.Circuits.Types

namespace SP1Clean.Readers.MemoryAccess

/-- A read or write advances the memory timestamp at a single address. -/
structure Inputs (F : Type) where
  /-- Previous word and timestamp witness supplied by the chip. -/
  mem : Circuits.Types.MemoryAccessCols F
  /-- High limb of the current instruction clock. -/
  clk_high : F
  /-- Low clock limb before the memory access adds one. -/
  clk_low : F
  /-- Low limb of the address computed by `AddressOperation`. -/
  addr0 : F
  /-- Middle limb of the memory address. -/
  addr1 : F
  /-- High limb of the memory address. -/
  addr2 : F
  /-- Word at the new timestamp. Reads preserve the previous word and writes use the store value. -/
  new_value : (Word F)
  /-- Enables the timestamp checks and the pair of Memory messages. -/
  is_real : F
deriving ProvableStruct
provable_struct_eval_lemmas Inputs

end SP1Clean.Readers.MemoryAccess
