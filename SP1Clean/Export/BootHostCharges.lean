/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.BootHostBudget
public import SP1Clean.Export.BootTotals

/-! # Nonwrapping host charges

Every queue marker costs eight bytes. Checking both marker counts against an
eighth of the budget bounds the seven extra bytes per marker. A third check
caps the three output streams together with the fixed host overhead. Even
before the final comparison, the outgoing total is then at most three budgets
and seven eighths, below the field characteristic on the release preset.
-/

public section

namespace SP1Clean.Export.BootHostCheck

open FormalModel BootHostBudget

/-- Bind a field expression to an address and check its public ceiling. -/
@[expose] def Checked (add : AddressSum.Inputs SP1Field → Prop) (limit : Nat) (a : fields 3 SP1Field) (v : SP1Field) : Prop :=
  BootTotals.Bounded add limit a ∧ BootWordKey.scalar a = v

/-- Intermediate subtotals need no address outside the range check. -/
@[expose] def Within (add : AddressSum.Inputs SP1Field → Prop) (limit : Nat) (v : SP1Field) : Prop :=
  ∃ a, Checked add limit a v

theorem checked_iff (limit : Nat) (a : fields 3 SP1Field) (k : Nat)
    (bound : limit < SP1Prime) (small : k < SP1Prime) :
    Checked AddressSum.Spec limit a (k : SP1Field) ↔ k ≤ limit ∧ a = Address.ofNat k := by
  rw [Checked, BootTotals.bounded_iff (bound.trans (by decide))]
  constructor
  · rintro ⟨⟨n, le, rfl⟩, val⟩
    have hn := le.trans_lt bound
    rw [BootWordKey.scalar_eq, Address.toNat_ofNat _ (hn.trans (by decide))] at val
    have same := congrArg ZMod.val val
    rw [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt small] at same
    subst n
    exact ⟨le, rfl⟩
  · rintro ⟨le, rfl⟩
    exact ⟨⟨k, le, rfl⟩, ((BootQueueCounts.address_iff (Address.ofNat k) k small).mpr rfl).2⟩

theorem within_iff (limit k : Nat) (bound : limit < SP1Prime) (small : k < SP1Prime) :
    Within AddressSum.Spec limit (k : SP1Field) ↔ k ≤ limit := by
  constructor
  · rintro ⟨a, ok⟩
    exact ((checked_iff limit a k bound small).mp ok).1
  · intro le
    exact ⟨Address.ofNat k, (checked_iff limit _ k bound small).mpr ⟨le, rfl⟩⟩

/-- The two public guards precede three intermediate bounds and the two host totals.
Both live counts include one slot per marker. -/
@[expose] def Charges (add : AddressSum.Inputs SP1Field → Prop) (c : BootClaim) (src dst : fields 3 SP1Field)
    (ms ls mt lt stdout stderr retained : SP1Field) : Prop :=
  initial c 0 0 ≤ c.limits.boundaryBytes ∧ c.output.length ≤ c.limits.boundaryBytes ∧
  Within add (c.limits.boundaryBytes / 8) ms ∧ Within add (c.limits.boundaryBytes / 8) mt ∧
  Within add c.limits.boundaryBytes (117 + (c.output.length : SP1Field) + stdout + stderr) ∧
  Checked add c.limits.boundaryBytes src ((initial c 0 0 : SP1Field) + 7 * ms + ls) ∧
  Checked add c.limits.boundaryBytes dst
    (117 + (c.output.length : SP1Field) + 7 * mt + lt + stdout + stderr + retained)

/-- For counts within the tape capacities the checks characterize exactly
the two host budgets and the unique address limbs carrying each charge. -/
theorem charges_iff (c : BootClaim) (src dst : fields 3 SP1Field)
    (ms ls mt lt stdout stderr used : Nat)
    (small : c.limits.boundaryBytes ≤ 2^29 + 124)
    (srcMarkers : ms ≤ ls) (srcLive : ls ≤ c.limits.boundaryBytes)
    (dstMarkers : mt ≤ lt) (dstLive : lt ≤ c.limits.boundaryBytes)
    (out : stdout ≤ c.limits.boundaryBytes) (err : stderr ≤ c.limits.boundaryBytes) :
    Charges AddressSum.Spec c src dst ms ls mt lt stdout stderr (hooks c used) ↔
      initial c ms ls ≤ c.limits.boundaryBytes ∧
      final c mt lt stdout stderr used ≤ c.limits.boundaryBytes ∧
      src = Address.ofNat (initial c ms ls) ∧
      dst = Address.ofNat (final c mt lt stdout stderr used) := by
  have bound : c.limits.boundaryBytes < SP1Prime := small.trans_lt (by decide)
  have eighth : c.limits.boundaryBytes / 8 < SP1Prime := by omega
  have output : (117 : SP1Field) + c.output.length + stdout + stderr =
      ((117 + c.output.length + stdout + stderr : Nat) : SP1Field) := by
    simp only [Nat.cast_add, Nat.cast_ofNat]
  have start : (initial c 0 0 : SP1Field) + 7 * (ms : SP1Field) + ls = (initial c ms ls : SP1Field) := by
    simp [initial]
  have stop : (117 : SP1Field) + c.output.length + 7 * (mt : SP1Field) + lt + stdout + stderr + hooks c used =
      (final c mt lt stdout stderr used : SP1Field) := by
    simp only [final, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [Charges, output, start, stop,
    within_iff _ _ eighth ((srcMarkers.trans srcLive).trans_lt bound),
    within_iff _ _ eighth ((dstMarkers.trans dstLive).trans_lt bound)]
  constructor
  · rintro ⟨fixed, publicOut, left, right, streams, first, last⟩
    have outputs : 117 + c.output.length + stdout + stderr < SP1Prime := by
      unfold SP1Prime
      omega
    have subtotal := (within_iff _ _ bound outputs).mp streams
    have incoming : initial c ms ls < SP1Prime := by
      unfold initial at fixed ⊢
      unfold SP1Prime
      omega
    have outgoing : final c mt lt stdout stderr used < SP1Prime := by
      have := hooks_add_used c used
      unfold initial at fixed
      unfold final SP1Prime
      omega
    obtain ⟨lo, l⟩ := (checked_iff _ _ _ bound incoming).mp first
    obtain ⟨hi, r⟩ := (checked_iff _ _ _ bound outgoing).mp last
    exact ⟨lo, hi, l, r⟩
  · rintro ⟨lo, hi, l, r⟩
    have first := (checked_iff _ _ _ bound (lo.trans_lt bound)).mpr ⟨lo, l⟩
    have last := (checked_iff _ _ _ bound (hi.trans_lt bound)).mpr ⟨hi, r⟩
    unfold initial at lo
    unfold final at hi
    have subtotal : 117 + c.output.length + stdout + stderr ≤ c.limits.boundaryBytes := by omega
    exact ⟨by unfold initial; omega, by omega, by omega, by omega,
      (within_iff _ _ bound (subtotal.trans_lt bound)).mpr subtotal, first, last⟩

end SP1Clean.Export.BootHostCheck
