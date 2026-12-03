import SP1Clean.Export.BoundaryPayloadInstallation
import Clean.Backends.Program

/-! # Lowering the installed native verifier to Clean's backend program -/

namespace SP1Clean.Export

/-- Lower the complete native shard verifier for the supplied boundary and scheduler fuel. -/
def lowerNativeAir (ctx : InstalledAssembly.Context) (fuel : ℕ) :
    Except Backends.LoweringError (Backends.Program (ZMod SP1Prime)) :=
  Backends.lower (NativeShard.SpatialReads.Payload.assembly ctx) fuel

end SP1Clean.Export
