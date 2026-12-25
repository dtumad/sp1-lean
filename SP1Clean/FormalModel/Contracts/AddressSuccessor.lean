module

public import SP1Clean.FormalModel.Contracts.AddressDiv8

/-! # Natural succession of a canonical three-limb address

The successor of the maximal guest address is the one-past endpoint. Its high
limb is 65536. Every smaller input has a canonical successor in three limbs.
-/

public section

namespace SP1Clean.AddressSuccessor

variable {p : ℕ} [Fact p.Prime]

/-- The exact one-past endpoint, represented using the extra value of the high limb. -/
@[expose] def onePast : fields 3 (ZMod p) := #v[0,0,65536]

/-- Exact natural succession, including the only noncanonical result. -/
structure Spec (input output : fields 3 (ZMod p)) : Prop where
  /-- The natural value grows by one through every carry. -/
  value : Address.toNat output = Address.toNat input + 1
  /-- The result has three unsigned 16-bit limbs exactly when the new address fits. -/
  bounded : Address.Bounded output ↔ Address.toNat input + 1 < 2^48
  /-- The last representable input returns the one-past endpoint. -/
  maximal : Address.toNat input = 2^48-1 → output = onePast

/-- Dividing a guest byte address by eight leaves room even for the largest final word's
exclusive successor. Its value is the canonical natural word index plus one. -/
theorem Spec.div8_successor {i : AddressDiv8.Inputs (ZMod p)} {d : AddressDiv8.Output (ZMod p)}
    {next : fields 3 (ZMod p)} (checked : AddressDiv8.Spec i d) (step : Spec d.quotient next) :
    Address.Bounded next ∧ Address.toNat next = Word.toNat i.value / 8 + 1 := by
  obtain ⟨_,width,_,index,_⟩ := checked
  exact ⟨step.bounded.mpr (by rw [index]; omega),step.value.trans (congrArg (·+1) index)⟩

/-- The result agrees limb-for-limb with the aligned-word witness constructor. -/
theorem Spec.div8_canonical [Fact (2^17 < p)] {i : AddressDiv8.Inputs (ZMod p)} {d : AddressDiv8.Output (ZMod p)}
    {next : fields 3 (ZMod p)} (checked : AddressDiv8.Spec i d) (step : Spec d.quotient next) :
    next = Address.ofNat (Word.toNat i.value / 8 + 1) := by
  obtain ⟨bounded,value⟩ := step.div8_successor checked
  rw [← value,Address.ofNat_toNat bounded]

end SP1Clean.AddressSuccessor
