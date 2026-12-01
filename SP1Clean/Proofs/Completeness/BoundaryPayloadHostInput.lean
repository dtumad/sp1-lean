import SP1Clean.Proofs.Completeness.BoundaryPayloadMeaning

/-! # Constructing signed host rows from original released headers

The two clocks are converted through their own native encodings. The consumed
and produced values are the exact semantic host change of the actual route.
-/

namespace SP1Clean.BoundaryPayload
open Circuit Semantics WriteEffects
private abbrev F := ZMod SP1Prime

/-- Recover the shared clock chunks from the original three 16-bit WRITE limbs. -/
def hostClockParts (a : fields 3 F) : ClockParts F :=
  ⟨a[0],(a[1].val%256 : ℕ),(a[1].val/256 : ℕ),a[2]⟩

/-- Splitting the middle limb preserves the canonical WRITE clock without any restriction beyond its encoding. -/
theorem hostClockParts_spec (a : fields 3 F) (bounded : Address.Bounded a) :
    (hostClockParts a).Bounded ∧ (hostClockParts a).address = a := by
  have mid := bounded 1
  have small : a[1].val/256 < 256 := by change a[1].val < 65536 at mid; omega
  constructor
  · refine ⟨bounded 0,?_,?_,bounded 2⟩
    · change ((a[1].val%256 : ℕ) : F).val < 256
      rw [ZMod.val_natCast_of_lt (by have := Nat.mod_lt a[1].val (by decide : 0 < 256); change _ < 2130706433; omega)]
      exact Nat.mod_lt _ (by decide)
    · change ((a[1].val/256 : ℕ) : F).val < 256
      rw [ZMod.val_natCast_of_lt (show a[1].val/256 < 2130706433 by omega)]
      exact small
  · have join : (a[1].val%256 : ℕ) + a[1].val/256 * 256 = a[1].val := by omega
    have field := congrArg (fun n : ℕ => (n : F)) join
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] at field
    ext i h
    interval_cases i
    · rfl
    · exact field
    · rfl

/-- The unpadded READ length comes directly from its original header. -/
def Host.readInput (clock : ClockParts F) (n : ℕ) : Host F :=
  ⟨1,clock,0,Address.ofNat n,Address.ofNat (n+8),Address.ofNat 0,1⟩

/-- The released WRITE route determines the exact two natural counts. -/
def Host.writeInput (clock : ClockParts F) (fd : BitVec 64) (n : ℕ) : Host F :=
  let route := WriteRoute.ofDescriptor fd
  let change := route.payloadChange n
  ⟨0,clock,(route.tag : F),Address.ofNat n,Address.ofNat change.consumed,Address.ofNat change.produced,1⟩

private theorem repack (a : fields 3 F) : #v[a[0],a[1],a[2]] = a := by
  ext i h
  interval_cases i <;> rfl

private theorem encode_eight : Address.ofNat (p := SP1Prime) 8 = #v[8,0,0] := by decide

private theorem empty_valid : AddressSum.Spec (p := SP1Prime) ⟨#v[0,0,0],#v[0,0,0],Address.ofNat 0⟩ :=
  AddressSum.spec_ofNat 0 0 (by decide)

/-- A genuine READ removing its length prefix gives a valid native receiver. -/
theorem Host.readInput_valid (clock : ClockParts F) (n : ℕ) (bounded : clock.Bounded) (fits : n+8 < 2^48) :
    (Host.readInput clock n).Valid := by
  refine ⟨Or.inr rfl,Or.inr rfl,bounded,Address.bounded_ofNat _,?_,?_⟩
  · simpa only [Host.readInput,Host.spent,Host.scaleLength,sub_self,zero_mul,add_zero,one_mul,mul_one,repack,encode_eight]
      using (AddressSum.spec_ofNat (p := SP1Prime) n 8 fits)
  · simpa only [Host.readInput,Host.made,Host.scaleLength,sub_self,zero_mul,mul_zero]
      using empty_valid

private def forRoute (clock : ClockParts F) (route : WriteRoute) (n : ℕ) : Host F :=
  ⟨0,clock,(route.tag : F),Address.ofNat n,Address.ofNat (route.payloadChange n).consumed,Address.ofNat (route.payloadChange n).produced,1⟩

private theorem route_sums (clock : ClockParts F) (n : ℕ) (route : WriteRoute) (fits : n+8 < 2^48) :
    AddressSum.Spec ((forRoute clock route n).spent (routeFlags route)) ∧
      AddressSum.Spec ((forRoute clock route n).made (routeFlags route)) := by
  have e : AddressSum.Spec (p := SP1Prime) ⟨Address.ofNat n,#v[8,0,0],Address.ofNat (8+n)⟩ := by
    rw [Nat.add_comm 8 n,← encode_eight]
    exact AddressSum.spec_ofNat n 8 fits
  have z : AddressSum.Spec (p := SP1Prime) ⟨#v[0,0,0],#v[8,0,0],Address.ofNat 8⟩ := by
    rw [← encode_eight]
    exact AddressSum.spec_ofNat 0 8 (by decide)
  have copy : AddressSum.Spec (p := SP1Prime) ⟨Address.ofNat n,#v[0,0,0],Address.ofNat n⟩ := by
    have zero : Address.ofNat (p := SP1Prime) 0 = #v[0,0,0] := by decide
    simpa only [Nat.add_zero,zero] using (AddressSum.spec_ofNat (p := SP1Prime) n 0 (by omega))
  cases route
  all_goals
    simp only [forRoute,Host.spent,Host.made,Host.scaleLength,routeFlags,DispatchFlags.hook,
      WriteRoute.payloadChange,sub_zero,sub_self,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,repack]
    constructor <;> first | exact empty_valid | exact e | exact z | exact copy

/-- Each actual classified WRITE, including a hook with arbitrarily many returned buffers,
has a valid signed host row under the original length representation. -/
theorem Host.writeInput_valid (clock : ClockParts F) (fd : BitVec 64) (n : ℕ) (bounded : clock.Bounded)
    (fits : n+8 < 2^48) : (Host.writeInput clock fd n).Valid := by
  refine ⟨Or.inr rfl,Or.inl rfl,bounded,Address.bounded_ofNat _,?_⟩
  change AddressSum.Spec ((forRoute clock (WriteRoute.ofDescriptor fd) n).spent (flagsFor ((WriteRoute.ofDescriptor fd).tag : F))) ∧
    AddressSum.Spec ((forRoute clock (WriteRoute.ofDescriptor fd) n).made (flagsFor ((WriteRoute.ofDescriptor fd).tag : F)))
  rw [semantic_flags]
  exact route_sums _ _ _ fits

end SP1Clean.BoundaryPayload
