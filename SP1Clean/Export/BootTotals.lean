import SP1Clean.Export.BootQueueCounts

/-! # Accumulating field counts beyond the field characteristic

Each column count is smaller than the field modulus. Their sum need
not be. Lift each count separately and use the checked three-limb
adder throughout. The list length and addition schedule are public.
-/

namespace SP1Clean.Export.BootTotals
open BootQueueCounts
private abbrev Fp := ZMod SP1Prime

/-- The range check on each operand excludes field aliases.
The empty sum reuses the initial limbs directly. -/
def Accumulate (coordinate : fields 3 Fp → Prop) (add : AddressSum.Inputs Fp → Prop)
    (base : fields 3 Fp) : List Fp → fields 3 Fp → Prop
  | [], out => out = base
  | x :: xs, out => ∃ a rest, (coordinate a ∧ BootWordKey.scalar a = x) ∧
      Accumulate coordinate add base xs rest ∧ add ⟨rest, a, out⟩

/-- A checked addition on canonical limbs fixes all three result limbs. -/
theorem add_iff (a b : Nat) (small : a+b < 2^48) (out : fields 3 Fp) :
    AddressSum.Spec ⟨Address.ofNat a, Address.ofNat b, out⟩ ↔
      out = Address.ofNat (a+b) := by
  constructor
  · rintro ⟨_, _, valid, eq⟩
    change Address.toNat out = Address.toNat (Address.ofNat (p := SP1Prime) a) +
      Address.toNat (Address.ofNat (p := SP1Prime) b) at eq
    rw [Address.toNat_ofNat _ (by omega), Address.toNat_ofNat _ (by omega)] at eq
    exact (Address.ofNat_toNat valid).symm.trans (congrArg Address.ofNat eq)
  · rintro rfl
    exact AddressSum.spec_ofNat _ _ small

/-- A bound on the total suffices for every intermediate addition. -/
theorem accumulate_iff (base : Nat) (xs : List Nat) (small : ∀ x ∈ xs, x < SP1Prime)
    (fits : base + xs.sum < 2^48) (out : fields 3 Fp) :
    Accumulate BootWordCheck.coordinate AddressSum.Spec (Address.ofNat base)
      (xs.map (fun x : Nat => (x : Fp))) out ↔ out = Address.ofNat (base + xs.sum) := by
  induction xs generalizing out with
  | nil => simp [Accumulate]
  | cons x xs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp small
    rw [List.sum_cons] at fits
    rw [List.map_cons, Accumulate, List.sum_cons,
      show base + (x + xs.sum) = base + xs.sum + x by omega]
    simp only [address_iff _ _ here, ih rest (by omega)]
    constructor
    · rintro ⟨_, _, rfl, rfl, checked⟩
      exact (add_iff _ _ (by omega) out).mp checked
    · intro eq
      exact ⟨_, _, rfl, rfl, (add_iff _ _ (by omega) out).mpr eq⟩

/-- Canonical addresses are injective below their physical capacity. -/
theorem ofNat_injective {x y : Nat} (hx : x < 2^48) (hy : y < 2^48) :
    Address.ofNat (p := SP1Prime) x = Address.ofNat y ↔ x = y := by
  refine ⟨fun eq => ?_, congrArg Address.ofNat⟩
  simpa only [Address.toNat_ofNat _ hx, Address.toNat_ofNat _ hy] using congrArg Address.toNat eq

/-- A nonnegative slack enforces a public upper bound in the three-limb adder. -/
def Bounded (add : AddressSum.Inputs Fp → Prop) (limit : Nat) (a : fields 3 Fp) : Prop :=
  ∃ slack, add ⟨a, slack, Address.ofNat limit⟩

theorem bounded_iff {limit : Nat} (small : limit < 2^48) (a : fields 3 Fp) :
    Bounded AddressSum.Spec limit a ↔ ∃ k ≤ limit, a = Address.ofNat k := by
  constructor
  · rintro ⟨slack, bounded, _, _, eq⟩
    change Address.toNat (Address.ofNat (p := SP1Prime) limit) =
      Address.toNat a + Address.toNat slack at eq
    rw [Address.toNat_ofNat _ small] at eq
    exact ⟨Address.toNat a, by omega, (Address.ofNat_toNat bounded).symm⟩
  · rintro ⟨k, hk, rfl⟩
    have ok := AddressSum.spec_ofNat (p := SP1Prime) k (limit - k) (by omega)
    rw [Nat.add_sub_of_le hk] at ok
    exact ⟨_, ok⟩

/-- Compare the two nonnegative totals, avoiding field subtraction on a signed delta. -/
def Delta (coordinate : fields 3 Fp → Prop) (add : AddressSum.Inputs Fp → Prop)
    (limit base : Nat) (debit credit : List Fp) (out : fields 3 Fp) : Prop :=
  base ≤ limit ∧ Bounded add limit out ∧ ∃ total,
    Accumulate coordinate add out debit total ∧
    Accumulate coordinate add (Address.ofNat base) credit total

/-- If the semantic change balances, the only accepted result is its exact value,
and both endpoints must fit the public allowance. -/
theorem delta_iff {limit base result : Nat} {ds cs : List Nat}
    (fits : limit + ds.sum < 2^48) (fits' : limit + cs.sum < 2^48)
    (small : ∀ d ∈ ds, d < SP1Prime) (small' : ∀ c ∈ cs, c < SP1Prime)
    (balanced : result + ds.sum = base + cs.sum) (out : fields 3 Fp) :
    Delta BootWordCheck.coordinate AddressSum.Spec limit base
      (ds.map (fun x : Nat => (x : Fp))) (cs.map (fun x : Nat => (x : Fp))) out ↔
      base ≤ limit ∧ result ≤ limit ∧ out = Address.ofNat result := by
  rw [Delta, bounded_iff (by omega)]
  refine and_congr_right fun room => ?_
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, common, debit, credit⟩
    have left := (accumulate_iff k ds small (by omega) common).mp debit
    have right := (accumulate_iff base cs small' (by omega) common).mp credit
    have same := (ofNat_injective (x := k + ds.sum) (y := base + cs.sum)
      (by omega) (by omega)).mp (left.symm.trans right)
    have eq : k = result := by omega
    exact ⟨by omega, congrArg Address.ofNat eq⟩
  · rintro ⟨bound, rfl⟩
    refine ⟨⟨_, bound, rfl⟩, Address.ofNat (result + ds.sum),
      (accumulate_iff _ _ small (by omega) _).mpr rfl,
      (accumulate_iff _ _ small' (by omega) _).mpr ?_⟩
    exact congrArg Address.ofNat balanced

/-- The boundary charge adds the eight-byte Sail output length word exactly once. -/
def Charge (add : AddressSum.Inputs Fp → Prop) (limit : Nat)
    (ram host out : fields 3 Fp) : Prop :=
  Bounded add limit out ∧ ∃ partialCost,
    add ⟨ram, host, partialCost⟩ ∧ add ⟨partialCost, Address.ofNat 8, out⟩

theorem charge_iff {limit ram host : Nat} (small : limit ≤ 2^29+124)
    (mem : ram ≤ limit) (io : host ≤ limit) (out : fields 3 Fp) :
    Charge AddressSum.Spec limit (Address.ofNat ram) (Address.ofNat host) out ↔
      ram + host + 8 ≤ limit ∧ out = Address.ofNat (ram + host + 8) := by
  have first : ram + host < 2^48 := by omega
  have last : ram + host + 8 < 2^48 := by omega
  rw [Charge, bounded_iff (by omega)]
  constructor
  · rintro ⟨⟨v, le, rfl⟩, part, h, h'⟩
    obtain rfl := (add_iff _ _ first _).mp h
    have eq := (add_iff _ _ last _).mp h'
    have same := (ofNat_injective (x := v) (by omega) last).mp eq
    exact ⟨by omega, eq⟩
  · rintro ⟨le, rfl⟩
    exact ⟨⟨_, le, rfl⟩, _, AddressSum.spec_ofNat _ _ first, AddressSum.spec_ofNat _ _ last⟩

end SP1Clean.Export.BootTotals
