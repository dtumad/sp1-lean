module

public import Clean.Circuit.Channel
public import SP1Clean.Math.Word

/-! # Open gaps in the original ordered Memory inventory

An edge carries the previous and current four-limb ranks in this order. The ordered
walk supplies each requested edge. Its structural channel grants no absence property.
-/

public section

open Clean

namespace SP1Clean.OrderedMemoryGap

/-- Previous and current ranks, retaining the fourth limb of the final sentinel. -/
@[expose] def channel {p : ℕ} : Channel (ZMod p) (ProvablePair Word Word) where
  name := "sp1.native.memory_gap"
  Guarantees _ _ := True

end SP1Clean.OrderedMemoryGap
