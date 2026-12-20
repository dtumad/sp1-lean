module

import SP1Clean.Export.BoundaryPayloadSourceRecords
public import SP1Clean.Proofs.Completeness.MemoryPayload

/-! # Evaluating the semantic RAM cost of one original physical message -/

public section

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Semantics

/-- Signed change in eight live RAM bytes of one authentic memory transfer before the cut. -/
@[expose] def ramBefore (cut : ℕ) (m : HostRamAccessChip.Message (ZMod SP1Prime)) : ℤ :=
  if clkNat m.clk_high m.clk_low < cut then
    (TraceGen.MemoryHistoryAccess.liveOctets m.current.toBitVec64 : ℤ) -
      TraceGen.MemoryHistoryAccess.liveOctets m.previous.toBitVec64
  else 0

end SP1Clean.Export.NativeShard.SpatialReads.Payload
