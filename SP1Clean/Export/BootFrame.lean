module

public import SP1Clean.Export.BootWriteCursor
import SP1Clean.Export.BootTotals

/-! # The public boot header with a variable final clock

A successful boot retires at least the HALT call. The initial time is one.
We check the lower bound of two by the same three-limb adder used for
resource bounds. Only four range-checked limbs of the header are private.
All other fields, including the execution flag, are fixed at installation.
-/

public section

open Clean

namespace SP1Clean.Export.BootFrame
open Circuit Air.Flat Semantics Machine FormalModel BootExecution BootWriteCursor

/-- A nonnegative difference witnesses advancement past the initial clock. -/
@[expose] def Advanced (add : AddressSum.Inputs SP1Field → Prop) (p : ClockParts SP1Field) : Prop :=
  ∃ d, add ⟨Address.ofNat 2, d, p.address⟩

theorem advanced_iff (p : ClockParts SP1Field) (ok : p.Bounded) :
    Advanced AddressSum.Spec p ↔ 1 < clkNat p.high24 p.low24 := by
  rw [← p.time ok]
  constructor
  · rintro ⟨d, _, _, _, same⟩
    change Address.toNat p.address = Address.toNat (Address.ofNat (p := SP1Prime) 2) + Address.toNat d at same
    rw [Address.toNat_ofNat _ (by decide)] at same
    omega
  · intro step
    have bound := Address.toNat_lt (p.address_bounded ok)
    refine ⟨Address.ofNat (Address.toNat p.address - 2), ?_⟩
    rw [BootTotals.add_iff 2 (Address.toNat p.address - 2) (by omega), Nat.add_sub_of_le step,
      Address.ofNat_toNat (p.address_bounded ok)]

private def split (n : Nat) : ClockParts SP1Field :=
  ⟨(n % 2^16 : Nat), (n / 2^16 % 2^8 : Nat), (n / 2^24 % 2^8 : Nat), (n / 2^32 % 2^16 : Nat)⟩

private theorem recover (p : ClockParts SP1Field) (ok : p.Bounded) :
    p = split (clkNat p.high24 p.low24) := by
  rw [← p.time ok]
  obtain ⟨a, b, d, e⟩ := ok
  have room : p.midLow.val + p.midHigh.val * 256 < SP1Prime := by
    have : 2^16 < SP1Prime := by decide
    omega
  have mid : (p.midLow + p.midHigh * 256).val = p.midLow.val + p.midHigh.val * 256 := by
    have lift : ((p.midLow.val + p.midHigh.val * 256 : Nat) : SP1Field) = p.midLow + p.midHigh * 256 := by simp
    rw [← lift, ZMod.val_natCast_of_lt room]
  have total : Address.toNat p.address =
      p.low.val + (p.midLow.val + p.midHigh.val * 256) * 2^16 + p.high.val * 2^32 := by
    rw [← mid]
    rfl
  rw [total]
  let n := p.low.val + (p.midLow.val + p.midHigh.val * 256) * 2^16 + p.high.val * 2^32
  have lo : n % 2^16 = p.low.val := by unfold n; omega
  have ml : n / 2^16 % 2^8 = p.midLow.val := by unfold n; omega
  have mh : n / 2^24 % 2^8 = p.midHigh.val := by unfold n; omega
  have hi : n / 2^32 % 2^16 = p.high.val := by unfold n; omega
  change p = split n
  rw [split, lo, ml, mh, hi]
  simp

private def setClock (h : SP1PublicIO SP1Field) (p : ClockParts SP1Field) : SP1PublicIO SP1Field :=
  { h with
    final_clk_0_16 := p.low, final_clk_16_24 := p.midLow,
    final_clk_24_32 := p.midHigh, final_clk_32_48 := p.high }

/-- Time two supplies the public execution flag. Its four clock limbs
are replaced by the four input limbs without decoding the opening. -/
def expected (c : BootClaim) (p : ClockParts SP1Field) : SP1PublicIO SP1Field :=
  setClock (SP1StateBoundary.ofEndpoints 1 (c.boot []).pc 2 haltPc c.exitCode.toNat c.commitments) p

private theorem filled (pc : BitVec 64) (exit : Nat) (commits : CommitmentStatement)
    (n : Nat) (step : 1 < n) :
    setClock (SP1StateBoundary.ofEndpoints 1 pc 2 haltPc exit commits) (split n) =
      SP1StateBoundary.ofEndpoints 1 pc n haltPc exit commits := by
  simp only [setClock, split, SP1StateBoundary.ofEndpoints, ite_eq_right (Nat.ne_of_lt step),
    ite_eq_right (by decide : (1 : Nat) ≠ 2)]

/-- At the original header coordinates the field template is the complete native header. -/
theorem expected_eq (c : BootClaim) (cells : Array SP1Field)
    (ok : (parts (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field)))).Bounded)
    (step : 1 < endpointClock cells) :
    expected c (parts (SlotEnsemble.header SP1PublicIO (Environment.fromArray cells (.empty SP1Field)))) =
      bootHeader c cells := by
  rw [expected, recover _ ok]
  exact filled (c.boot []).pc c.exitCode.toNat c.commitments _ step

end SP1Clean.Export.BootFrame
