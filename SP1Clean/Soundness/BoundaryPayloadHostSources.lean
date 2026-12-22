module

public import SP1Clean.Math.SP1Field
public import SP1Clean.Native.Operations.BoundaryPayloadHost
public import SP1Clean.Proofs.Operations.CumulativeReadSource
public import SP1Clean.Proofs.Chips.HostHintReadChip.ResourceCharge

/-! # Signed resource receipts from the real host headers

The guarded HINT_READ header provides the very same length word checked against
its message, span and popped hint. The guarded WRITE dispatcher supplies its actual
route, three checked x12 limbs, and the canonical clock of the WRITE packet.
-/

public section

namespace SP1Clean.BoundaryPayload.HostSources
open Clean.Circuit Clean.Air.Flat CumulativeBudget WriteEffects

/-- The existing two source families already fund their cumulative work independently. -/
inductive Family where | hintRead | write
deriving DecidableEq

/-- The cumulative work receipt is preserved on both previously installed headers. -/
@[expose] def original (names : Names) : Family → Component SP1Field
  | .hintRead => HintSource.component names
  | .write => ReadSource.component names

/-- The original HINT_READ clock and unpadded, full low three limbs of the checked call length. -/
@[expose] def hint {T} [Zero T] [One T] (r : HostHintReadChip.Inputs T) : HostHeader T :=
  ⟨1,#v[r.call.clk_low,r.call.clk_high,0],0,#v[r.call.arg2[0],r.call.arg2[1],r.call.arg2[2]]⟩

/-- The actual classified route and length of the sampled WRITE buffer. -/
@[expose] def write {T} [Zero T] (r : Dispatch T) : HostHeader T :=
  ⟨0,r.request.header.clock,r.request.route,r.payloadLength⟩

/-- Both publications use the existing row activity, even for disabled padding. -/
@[expose] def projection (names : Names) : (f : Family) → Receipt.Projection SP1Field (original names f).Input HostHeader
  | .hintRead => ⟨fun r _ => r.2,fun r _ => hint r.1⟩
  | .write => ⟨fun r _ => r.2,fun r _ => write r.1⟩

/-- The physical publisher adds its new receipt with no additional private columns. -/
@[expose] def component (names : Names) (f : Family) : Component SP1Field where
  circuit := Receipt.circuit (original names f).circuit headerChannel (fun _ _ => trivial) (projection names f)
  generation := (original names f).generation
  Assumptions := (original names f).Assumptions
  circuit_assumptions_of_assumptions := (original names f).circuit_assumptions_of_assumptions

/-- All preceding ledgers and original checks survive the decoration on the very same arrays. -/
theorem sameRows (names : Names) (f : Family) : Component.SameRows (fun ch => ch ≠ headerChannel.toRaw)
    (component names f) (original names f) where
  name := rfl
  width := rfl
  fixed := by cases f <;> rfl
  constraints := Receipt.constraints _ _ (fun _ _ => trivial) _
  lookups := Receipt.lookups _ _ (fun _ _ => trivial) _
  interactions := Receipt.interactions _ _ (fun _ _ => trivial) _

end SP1Clean.BoundaryPayload.HostSources
