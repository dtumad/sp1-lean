module

public import SP1Clean.Export.BoundaryPayloadSourceRecords
public import SP1Clean.Proofs.Operations.WriteClassifiedRoute
public import SP1Clean.Semantics.Resources.HostPayloadChange

/-! # Reading signed payload changes from the original host headers

The HINT_READ span bounds the full x11 value before projecting its low three limbs.
The WRITE dispatch supplies the released descriptor and the original x12 length.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics WriteEffects BoundaryPayload

/-- The padding in the HINT_READ span implies that the complete guest length fits
in the three limbs exported by the physical publisher. -/
theorem hint_header_length {r : HostHintReadChip.Inputs SP1Field} (spec : HostHintReadChip.Spec r) :
    Address.toNat (HostSources.hint r).length = Word.toNat r.call.arg2 := by
  have span : HintReadSpan.Spec r.span := spec.2.2.2.2.2.2.2.1
  have endBound := span.2.2.1.2.2
  rw [← spec.2.2.2.1] at endBound
  have bound : Word.toNat r.call.arg2 < 2^48 := by omega
  rw [Word.toNat_def] at bound ⊢
  change r.call.arg2[0].val + r.call.arg2[1].val * 2^16 + r.call.arg2[2].val * 2^32 = _
  omega

/-- Every classified WRITE header gives the signed difference of its released host effect. -/
theorem write_header_delta {d : Dispatch SP1Field} (valid : d.Valid) (classified : d.request.Valid) :
    hostDelta (HostSources.write d) =
      ((d.route.payloadChange d.request.header.length.toNat).produced : ℤ) -
        (d.route.payloadChange d.request.header.length.toNat).consumed := by
  have flags := valid.1.symm.trans (valid.route_flags classified)
  simp only [hostDelta,HostSources.write,zero_ne_one,ite_false,flags,valid.2.2.1,← valid.guest_length]
  cases d.route <;> simp [routeFlags,WriteRoute.payloadChange,DispatchFlags.hook]

/-- A HINT_READ carries the clock of the retiring ECALL and debits its unpadded item. -/
theorem hint_header_before (cut : ℕ) {r : HostHintReadChip.Inputs SP1Field} (spec : HostHintReadChip.Spec r) :
    hostBefore cut (HostSources.hint r) =
      if clkNat r.call.clk_high r.call.clk_low < cut then -(8 + (Word.toNat r.call.arg2 : ℤ)) else 0 := by
  have clock : hostClock (HostSources.hint r) = clkNat r.call.clk_high r.call.clk_low := by
    simp [hostClock,HostSources.hint,circuit_norm]
  rw [hostBefore,clock,hostDelta,ite_eq_left (show (HostSources.hint r).hint = 1 from rfl),hint_header_length spec]

end SP1Clean.Export.NativeShard.SpatialReads.Payload
