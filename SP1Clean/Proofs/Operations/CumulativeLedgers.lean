module

public import SP1Clean.Proofs.Operations.CumulativeBudget
public import Clean.Air.Balance
import ToClean.Air.GuardedLedger

/-! # Shared signed ledgers for cumulative resource accounting

The same charge and accumulator-state channels serve all resource keys. Physical charges,
additions and fixed-key terminals are typed separately. The proof uses the occurrence count
of each complete channel before recovering the selected key's natural ledger.
-/

public section

open Clean

namespace SP1Clean.CumulativeBudget
open Air.Flat Circuit
variable {p : ℕ} [Fact p.Prime]

/-- Select the occurrences for a single resource from a shared typed inventory. -/
@[expose] def atKey {α : Type*} (key : ZMod p) (items : List (ZMod p × α)) : List α :=
  items.filterMap (fun r => if r.1 = key then some r.2 else none)

omit [Fact p.Prime] in
private theorem atKey_map {α β : Type*} (key : ZMod p) (items : List (ZMod p × α)) (f : α → β) :
    atKey key (items.map fun r => (r.1,f r.2)) = (atKey key items).map f := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    by_cases hit : item.1 = key <;> simp [atKey,hit] at ih ⊢ <;> exact ih

omit [Fact p.Prime] in
private theorem atKey_append {α : Type*} (key : ZMod p) (xs ys : List (ZMod p × α)) :
    atKey key (xs++ys) = atKey key xs ++ atKey key ys := List.filterMap_append

/-- A full raw unit ledger with signed field balance recovers its typed message permutation,
including repeated payloads, at its own exact LogUp occurrence bound. -/
private theorem raw_units {M : TypeMap} [ProvableType M] (ch : Channel (ZMod p) M) (puts gets : List (M (ZMod p)))
    (fit : (puts.map ch.pushedValue ++ gets.map ch.pulledValue).length < p) :
    LogUpBalanced (puts.map ch.pushedValue ++ gets.map ch.pulledValue) ↔ puts.Perm gets := by
  apply Iff.intro _ ch.logUp_unit_of_perm
  intro raw
  apply (ch.balanced_unit_iff puts gets).mp
  apply Balance.logUp.balancedInteractions_of_balanced _ _ raw
  simpa only [Balance.logUp,ComputableRingChar.char_eq,ZMod.ringChar_zmod_n,decide_eq_true_eq] using fit

/-- The actual request and state balance tests on one shared pair of resource-tagged
channels. The terminal list carries one zero-origin push and one claimed-total pull per key. -/
@[expose] def Signed (charge state : Channel (ZMod p) (ProvablePair field (fields 3)))
    (work : List (ZMod p × fields 3 (ZMod p))) (rows : List (ZMod p × AddressSum.Inputs (ZMod p)))
    (ends : List (ZMod p × fields 3 (ZMod p))) : Prop :=
  let consumes := rows.map fun r => (r.1,r.2.right)
  let returns := (ends.map fun e => (e.1,Address.ofNat (p := p) 0)) ++ rows.map fun r => (r.1,r.2.result)
  let takes := ends ++ rows.map fun r => (r.1,r.2.left)
  LogUpBalanced (work.map charge.pushedValue ++ consumes.map charge.pulledValue) ∧
    LogUpBalanced (returns.map state.pushedValue ++ takes.map state.pulledValue)

omit [Fact p.Prime] in
private theorem atKey_count {α : Type*} [DecidableEq α] (key : ZMod p) (value : α) (rows : List (ZMod p × α)) :
    (atKey key rows).count value = rows.count (key,value) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨tag,b⟩ := r
    by_cases same : tag = key <;> by_cases yes : b = value <;>
      simp_all [atKey]

omit [Fact p.Prime] in
private theorem perm_keys {α : Type*} [DecidableEq α] (xs ys : List (ZMod p × α)) :
    xs.Perm ys ↔ ∀ key, (atKey key xs).Perm (atKey key ys) := by
  constructor
  · exact fun paid key => paid.filterMap _
  · intro all
    apply List.perm_iff_count.mpr
    rintro ⟨key,v⟩
    simpa only [atKey_count] using (List.perm_iff_count.mp (all key) v)

/-- Simultaneous per-key inventories are equivalent in both directions to the two shared
signed field equations at their actual occurrence counts. Keys without activity are included. -/
theorem signed_iff (charge state : Channel (ZMod p) (ProvablePair field (fields 3)))
    (work ends : List (ZMod p × fields 3 (ZMod p))) (rows : List (ZMod p × AddressSum.Inputs (ZMod p)))
    (workFit : work.length + rows.length < p) (stateFit : 2*(ends.length+rows.length) < p) :
    Signed charge state work rows ends ↔ ∀ key : ZMod p,
      (atKey key work).Perm ((atKey key rows).map (·.right)) ∧
      (((atKey key ends).map fun _ => Address.ofNat (p := p) 0) ++ (atKey key rows).map AddressSum.Inputs.result).Perm
        (atKey key ends ++ (atKey key rows).map AddressSum.Inputs.left) := by
  dsimp only [Signed]
  rw [raw_units charge work _ (by simpa only [List.length_append,List.length_map] using workFit),
    raw_units state _ _ (by simp only [List.length_append,List.length_map]; omega),perm_keys,perm_keys]
  simp only [atKey_append,atKey_map,atKey_map _ ends (fun _ => Address.ofNat (p := p) 0),forall_and]

/-- The shared complete signed ledgers recover the exact selected coordinate without
requiring separately registered channels or a separate table for that coordinate. -/
theorem accounts_of_signed (key : ZMod p) (limit : ℕ) (charges : List ℕ)
    (charge state : Channel (ZMod p) (ProvablePair field (fields 3))) {work ends : List (ZMod p × fields 3 (ZMod p))}
    {rows : List (ZMod p × AddressSum.Inputs (ZMod p))} {terminal : fields 3 (ZMod p)}
    (raw : Signed charge state work rows ends) (workFit : work.length + rows.length < p)
    (stateFit : 2*(ends.length+rows.length) < p) (valid : ∀ r ∈ rows, AddressSum.Spec r.2)
    (issued : atKey key work = charges.map (Address.ofNat (p := p))) (endRow : atKey key ends = [terminal])
    (bounded : Spec limit terminal) : Accounts limit charges (atKey key rows) terminal := by
  obtain ⟨request,totals⟩ := (signed_iff charge state work ends rows workFit stateFit).mp raw key
  rw [issued] at request
  simp only [endRow,List.map_singleton,List.singleton_append] at totals
  refine ⟨?_,request.symm,totals,bounded⟩
  intro row member
  obtain ⟨prior,live,hit⟩ := List.mem_filterMap.mp member
  split at hit
  · exact Option.some.inj hit ▸ valid prior live
  · contradiction

end SP1Clean.CumulativeBudget
