module

import SP1Clean.Math.AddressLimbs
public import SP1Clean.Proofs.Completeness.BoundaryPayloadReceiverInputs
public import SP1Clean.Proofs.Completeness.BoundaryPayloadTape
public import ToClean.Air.DemandPadding

/-! # Locally checked padding inputs for the four dynamic payload tables

The exact demand height is the native table's height, including zero-height
empty demand. Zero gates carry neither a receipt nor a retirement transition.
-/

public section

namespace SP1Clean.BoundaryPayload
open Circuit Air.Flat WitnessGeneration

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

/-- The exact demand rows of a component with an embedded native activity field. -/
@[expose] def padded {R : Type*} (rows : List R) (padding : R) : List R := rows ++ List.replicate (demandPadding rows.length) padding

/-- Each component's padding is charged to its own height. -/
theorem padded_length {R : Type*} (rows : List R) (padding : R) : (padded rows padding).length = demandHeight rows.length := by
  simp only [padded,List.length_append,List.length_replicate,add_demandPadding]

/-- Local proofs cover all real and padded rows. -/
theorem padded_all {R : Type*} (rows : List R) (padding : R) (P : R → Prop)
    (real : ∀ r ∈ rows, P r) (pad : P padding) : ∀ r ∈ padded rows padding, P r := by
  intro r mem
  rcases List.mem_append.mp mem with old | new
  · exact real r old
  · exact (List.eq_of_mem_replicate new) ▸ pad

end SP1Clean.BoundaryPayload
