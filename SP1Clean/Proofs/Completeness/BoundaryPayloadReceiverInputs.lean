module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadHostInput
import Mathlib.Tactic.IntervalCases

/-! # Recovering native receiver inputs from the original signed records

A receiver reads the published bytes and clock directly. WRITE amounts are
calculated from the same five physical dispatch flags as its circuit. HINT_READ
retains the original two clock limbs and charges its eight-byte length prefix.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit WriteEffects Semantics

/-- The concrete receipt proved by the two RAM population circuits. -/
@[expose] def Ram.measured (r : Ram SP1Field) : Contribution SP1Field :=
  r.receipt (WordCount.count r.prior.toBitVec64) (WordCount.count r.next.toBitVec64)

/-- Data-only WRITE input, retaining the actual route tag. -/
@[expose] def Host.fromWriteHeader (h : HostHeader SP1Field) : Host SP1Field :=
  let flags := flagsFor h.route
  let n := Address.toNat h.length
  let consumed := if flags.hook = 1 then 8 else 0
  let produced := if flags.direct = 1 then 8+n else if flags.ignored = 1 ∨ flags.hook = 1 then 0 else n
  ⟨0,hostClockParts h.clock,h.route,h.length,Address.ofNat consumed,Address.ofNat produced,1⟩

/-- The original kind selects the proper clock encoding, including zero-length calls. -/
@[expose] def Host.fromHeader (h : HostHeader SP1Field) : Host SP1Field :=
  if h.hint = 1 then Host.readInput (ClockParts.split h.clock[1] h.clock[0]) (Address.toNat h.length) else Host.fromWriteHeader h

/-- The real HINT and WRITE source formats, before conversion to the common clock. -/
@[expose] def HostHeader.Encoded (h : HostHeader SP1Field) : Prop :=
  Address.Bounded h.length ∧ Address.toNat h.length + 8 < 2^48 ∧
    ((h.hint = 1 ∧ h.clock[0].val < 2^24 ∧ h.clock[1].val < 2^24 ∧ h.clock[2] = 0 ∧ h.route = 0) ∨
     (h.hint = 0 ∧ Address.Bounded h.clock))

private theorem repack (v : fields 3 SP1Field) : #v[v[0],v[1],v[2]] = v := by
  ext i h
  interval_cases i <;> rfl

/-- The two receiver projections give precisely the original header and a unit activity. -/
theorem Host.fromHeader_source (h : HostHeader SP1Field) (good : h.Encoded) :
    (fromHeader h).header = h ∧ (fromHeader h).active = 1 := by
  obtain ⟨bound,_,hint | write⟩ := good
  · obtain ⟨kind,low,high,zero,tag⟩ := hint
    obtain ⟨_,hi,lo⟩ := ClockParts.split_spec _ _ high low
    simp only [fromHeader,kind,ite_true]
    rw [Host.header_hint _ rfl]
    have clockEq : #v[h.clock[0],h.clock[1],0] = h.clock := by simpa only [← zero] using repack h.clock
    simp only [Host.readInput,hi,lo,Address.ofNat_toNat bound,clockEq]
    cases h
    simp_all only [and_self]
  · obtain ⟨kind,clk⟩ := write
    have off : h.hint ≠ 1 := kind ▸ zero_ne_one
    simp only [fromHeader,off,ite_false]
    rw [Host.header_write _ rfl]
    simp only [fromWriteHeader,(hostClockParts_spec _ clk).2]
    cases h
    simp_all only [and_self]

/-- On every native WRITE source the deterministic receiver agrees with a released input of the
same classified route. Only the five dispatch flags enter its arithmetic, and the full original tag is retained. -/
theorem Host.fromWriteHeader_eq (h : HostHeader SP1Field) (bounded : Address.Bounded h.length) (fd : BitVec 64)
    (route : h.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) :
    fromWriteHeader h = writeInput (hostClockParts h.clock) fd (Address.toNat h.length) := by
  simp only [fromWriteHeader,writeInput,route,semantic_flags,Address.ofNat_toNat bounded]
  cases WriteRoute.ofDescriptor fd <;> simp [routeFlags,DispatchFlags.hook,WriteRoute.payloadChange]

/-- All authentic READ lengths and released WRITE tags produce valid checked receiver rows. -/
theorem Host.fromHeader_valid (h : HostHeader SP1Field) (good : h.Encoded)
    (released : h.hint = 0 → ∃ fd, h.route = ((WriteRoute.ofDescriptor fd).tag : SP1Field)) : (fromHeader h).Valid := by
  obtain ⟨bound,fit,hint | write⟩ := good
  · obtain ⟨kind,low,high,_,_⟩ := hint
    simp only [fromHeader,kind,ite_true]
    exact readInput_valid _ _ (ClockParts.split_spec _ _ high low).1 fit
  · obtain ⟨kind,clk⟩ := write
    obtain ⟨fd,tag⟩ := released kind
    simp only [fromHeader,kind,zero_ne_one,ite_false]
    rw [fromWriteHeader_eq _ bound fd tag]
    exact writeInput_valid _ _ _ (hostClockParts_spec _ clk).1 fit

end SP1Clean.BoundaryPayload
