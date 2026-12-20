module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadReceiverInputs
public import SP1Clean.Proofs.Completeness.BoundaryPayloadTape

/-! # Locally checked padding inputs for the four dynamic payload tables

The exact demand height is the native table's height, including zero-height
empty demand. Zero gates carry neither a receipt nor a retirement transition.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat

private def idleClock : ClockParts SP1Field := ⟨0,0,0,0⟩

private theorem clockBound : idleClock.Bounded := by simp [idleClock,ClockParts.Bounded]

/-- Disabled RAM padding has two valid architectural zero words. -/
def Ram.padding : Ram SP1Field := ⟨idleClock,0,#v[0,0,0,0],#v[0,0,0,0],0⟩

/-- Padding uses the same clock and word checks as each physical transfer. -/
theorem Ram.padding_valid : IsBool padding.active ∧ padding.clock.Bounded ∧ padding.prior.isU64 ∧ padding.next.isU64 :=
  ⟨Or.inl rfl,clockBound,by apply Word.isU64_of_cases <;> norm_num [padding],by apply Word.isU64_of_cases <;> norm_num [padding]⟩

/-- A disabled READ carries locally consistent uncharged amounts. -/
def Host.padding : Host SP1Field := {Host.readInput idleClock 0 with active := 0}

theorem Host.padding_valid : padding.Valid :=
  ⟨Or.inl rfl,(Host.readInput_valid idleClock 0 clockBound (by decide)).2⟩

/-- A disabled grouping row advances neither the private ordinal nor either sum. -/
def Part.padding : Part SP1Field := ⟨⟨⟨0,0,0,0⟩,0,0⟩,⟨0,0,0,0⟩,0,0,0,0,0⟩

private theorem zeroAdd : AddressSum.Spec (p := SP1Prime) ⟨0,0,0⟩ :=
  by simpa only [Nat.add_zero, Address.ofNat_zero] using AddressSum.spec_ofNat (p := SP1Prime) 0 0 (by decide)

theorem Part.padding_valid : padding.Valid := by
  refine ⟨Or.inl rfl,Or.inl rfl,Or.inl (zero_add 0),rfl,?_,zeroAdd,zeroAdd⟩
  simpa only [padding,advance,active,zero_add,Address.zero_limbs] using zeroAdd

/-- Padding stays at the zero cut with a zero whole-event signed change. -/
def Retirement.padding : Retirement SP1Field := ⟨0,0,0,0,BoundaryPayload.encode SP1Prime 0 0 0 0,0⟩

theorem Retirement.padding_valid (limit : ℕ) : padding.Valid limit := by
  refine ⟨Or.inl rfl,?_,?_,Nat.le_refl _,
    BoundaryPayload.encode_valid limit 0 0 0 0 (by decide) (by decide) (by decide) (by decide) rfl (Nat.zero_le _)⟩
  · simpa only [padding, advance, Address.zero_limbs] using zeroAdd
  · simpa only [padding, Address.ofNat_zero] using Address.bounded_ofNat (p := SP1Prime) 0

/- Disabled rows issue no transfers, host calls, continuations or retirements. -/
theorem Ram.padding_inactive : padding.active = 0 := by rfl

theorem Host.padding_inactive : padding.active = 0 := by rfl

theorem Part.padding_gates : padding.active = 0 ∧ padding.more = 0 ∧ padding.last = 0 :=
  ⟨zero_add 0, rfl, rfl⟩

theorem Retirement.padding_inactive : padding.active = 0 := by rfl

end SP1Clean.BoundaryPayload
