module

public import SP1Clean.Native.Chips.LoadByteChip.Defs
public import Clean.Gadgets.ByteLookup

/-! # LoadByte with two fixed-byte lookups

A separately named alternative to `LoadByteChip.main`. Inputs, output columns and all
arithmetic constraints are unchanged. Only the selected-limb U8Range channel occurrence
is replaced by two lookups in Clean's fixed 256-row `Bytes` table. Multiplying both
lookup inputs by `isReal` preserves the original inactive-row byte freedom.
-/

public section

open Clean

namespace SP1Clean.LoadByteStaticChip

open Circuit
open LoadByteChip (Inputs Columns)
open SP1Clean.Channels (stateChannel byteChannel memoryChannel programChannel)

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]

local instance : Fact (p > 512) := ⟨by have := Fact.out (p := 2 ^ 17 < p); omega⟩

/-- Original LoadByte arithmetic and readers, with the selected pair checked by fixed lookups. -/
@[expose] def main (input : Var Inputs (ZMod p)) : Circuit (ZMod p) (Var Columns (ZMod p)) :=
  LoadByteChip.withByteCheck input fun gate low high => do
    lookup Gadgets.ByteTable (gate * low)
    lookup Gadgets.ByteTable (gate * high)

instance elaborated : ElaboratedCircuit (ZMod p) Inputs Columns main := by
  elaborate_circuit_with {
    -- Program joins through `ITypeReader`'s fetch pull; Memory through `MemoryAccess` and
    -- `RegisterWrite`.
    channelsWithGuarantees :=
      [byteChannel.toRaw, stateChannel.toRaw, programChannel.toRaw, memoryChannel.toRaw]
  }

/-- The alternative allocates exactly the same cells and returns the original row layout. -/
theorem output_eq_original (input : Var Inputs (ZMod p)) (offset : ℕ) :
    (elaborated (p := p)).output input offset =
      (LoadByteChip.elaborated (p := p)).output input offset := rfl

end SP1Clean.LoadByteStaticChip
