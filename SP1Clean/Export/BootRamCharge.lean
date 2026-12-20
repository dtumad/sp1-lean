module

public import SP1Clean.Export.BootRamTotals
public import SP1Clean.Export.BootTotals

/-! # The live RAM charge from eight old and eight new byte columns

The physical opening authenticates the old and new words once. Each
nonzero RAM byte contributes to one column. The count in a column is
bounded by the edit capacity, even if the sum over all columns is larger
than the field modulus.
-/

public section

open Clean

namespace SP1Clean.Export.BootRamCharge
open Circuit Semantics BootRamLanes BootRamSupport

variable {n : Nat}

/-- Use the public image's support and the checked byte decompositions. -/
@[expose] def Checked (test : Lane SP1Field → Prop) (coordinate : fields 3 SP1Field → Prop)
    (add : AddressSum.Inputs SP1Field → Prop) (s : MemorySnapshot) (limit : Nat)
    (a : BootRamBytes.Input n SP1Field) (out : fields 3 SP1Field) : Prop :=
  ∃ z, Valid test a z ∧ BootTotals.Delta coordinate add limit (support s)
    (List.ofFn (debit z)) (List.ofFn (credit z)) out

private theorem bounds {limit : Nat} (small : limit ≤ 2^29 + 124) (fit : n < SP1Prime)
    {k : Fin 8 → Nat} (bounded : ∀ i, k i ≤ n) :
    limit + (List.ofFn k).sum < 2^48 ∧ ∀ x ∈ List.ofFn k, x < SP1Prime := by
  constructor
  · have total : ∑ i, k i ≤ ∑ _i : Fin 8, n :=
      Finset.sum_le_sum fun i _ => bounded i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at total
    rw [List.sum_ofFn]
    unfold SP1Prime at fit
    omega
  · intro x mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact (bounded i).trans_lt fit

variable {limit : Nat} {s : MemorySnapshot} {x : BootChangeCheck.Input n SP1Field}
    {counts : BootChangeCheck.Counts s SP1Field} {w : ProvableVector BootRamBytes.Witness n SP1Field}

private theorem delta_iff (small : limit ≤ 2^29 + 124)
    (ok : BootChangeCheck.Valid s x counts) (bytes : (BootRamBytes.circuit n).Spec (x.1, w))
    {z : Flags n SP1Field} (checked : Valid lane.Spec (x.1, w) z) (out : fields 3 SP1Field) :
    let t := s.applyPatch (BootChangeCheck.entries x.1.1)
    BootTotals.Delta BootWordCheck.coordinate AddressSum.Spec limit (support s)
      (List.ofFn (debit z)) (List.ofFn (credit z)) out ↔
      support s ≤ limit ∧ support t ≤ limit ∧ out = Address.ofNat (support t) := by
  intro t
  obtain ⟨ds, cs, bound, values, balance⟩ := BootRamTotals.balance ok bytes checked
  obtain ⟨fd, sd⟩ := bounds (k := ds) small ok.1 (fun i => (bound i).1)
  obtain ⟨fc, sc⟩ := bounds (k := cs) small ok.1 (fun i => (bound i).2)
  have same : support t + (List.ofFn ds).sum = support s + (List.ofFn cs).sum := by
    rw [List.sum_ofFn, List.sum_ofFn]
    exact balance
  have left : debit z = fun i => (ds i : SP1Field) := funext fun i => (values i).1
  have right : credit z = fun i => (cs i : SP1Field) := funext fun i => (values i).2
  rw [left, right]
  simpa only [List.map_ofFn, Function.comp_def] using BootTotals.delta_iff fd fc sd sc same out

/-- An arbitrary accepted opening fixes the exact final support. Conversely
every in-budget patch has indicators and additions at the original capacity. -/
theorem checked_iff (small : limit ≤ 2^29 + 124)
    (ok : BootChangeCheck.Valid s x counts) (bytes : (BootRamBytes.circuit n).Spec (x.1, w))
    (out : fields 3 SP1Field) :
    let t := s.applyPatch (BootChangeCheck.entries x.1.1)
    Checked lane.Spec BootWordCheck.coordinate AddressSum.Spec s limit (x.1, w) out ↔
      support s ≤ limit ∧ support t ≤ limit ∧ out = Address.ofNat (support t) := by
  intro t
  constructor
  · rintro ⟨_, checked, valid⟩
    exact (delta_iff small ok bytes checked out).mp valid
  · intro valid
    obtain ⟨z, checked⟩ := supply (x.1, w)
    exact ⟨z, checked, (delta_iff small ok bytes checked out).mpr valid⟩

end SP1Clean.Export.BootRamCharge
