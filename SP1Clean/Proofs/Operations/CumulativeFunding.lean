module

public import SP1Clean.Proofs.Operations.CumulativePhysicalRows
import ToClean.Air.UnitBalance
import ToClean.Air.MessageFilter

/-! # Soundness of the shared stamped-charge and state ledgers

The complete Boolean-gated inventories of the installed components determine a natural
total. Actual stamps and repeated values survive the matching step. Dropping keys and
stamps after matching is sufficient to recover the sole registered terminal's value.
-/

public section

open Clean hiding Table

namespace SP1Clean.CumulativeBudget
open Circuit Air.Flat
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)

/-- Each leaf is the actual source payload and its original activity. -/
abbrev Source (p : ℕ) := Charge (ZMod p) × ZMod p

/-- Sum the unsigned lengths of all enabled WRITE charges in physical order. -/
@[expose] def activeReads (work : List (Source p)) : ℕ :=
  ((work.filter fun r => decide (r.2 = 1)).map fun r => Address.toNat r.1.2).sum

/-- All source charge publications and addition-row debits, including padding. -/
@[expose] def charged (work : List (Source p)) (adds : List (Addition (ZMod p))) : List (Interaction (ZMod p)) :=
  work.map (fun r => (chargeChannel names).pushedIfValue r.2 r.1) ++
  adds.map (fun r => (chargeChannel names).pulledIfValue r.active r.receipt)

/-- The previous and next running totals of every addition row. -/
@[expose] def steps (adds : List (Addition (ZMod p))) : List (Interaction (ZMod p)) :=
  adds.flatMap fun a => [(stateChannel names).pulledIfValue a.active a.prior,(stateChannel names).pushedIfValue a.active a.next]

/-- Boundary occurrences at zero and the claimed final value for one resource. -/
@[expose] def ends (key : ZMod p) (last : fields 3 (ZMod p)) : List (Interaction (ZMod p)) :=
  [(stateChannel names).pushedValue (key,Address.ofNat 0),(stateChannel names).pulledValue (key,last)]

/-- Every genuine balanced inventory recovers the exact natural value in its final limbs.
The endpoint and the two physically gated ledgers have already been selected from the
same assignment; padding and untrusted row order are unrestricted. -/
theorem charged_total (key : ZMod p) (last : fields 3 (ZMod p)) (work : List (Source p)) (adds : List (Addition (ZMod p)))
    (bits : ∀ r ∈ work, IsBool r.2) (localRows : ∀ a ∈ adds, IsBool a.active ∧ AddressSum.Spec a.sum)
    (paid : BalancedInteractions (charged names work adds)) (closed : BalancedInteractions (steps names adds ++ ends names key last)) :
    activeReads work = Address.toNat last := by
  let active := adds.filter fun r => decide (r.active = 1)
  let receipts := chargeChannel (p := p) names
  let states := stateChannel (p := p) names
  let edge := fun r : Addition (ZMod p) => (r.prior,r.next)
  have paired := receipts.gated_perm_of_balanced work Prod.snd Prod.fst adds Addition.active Addition.receipt bits (fun a m => (localRows a m).1) paid
  have stateBalance : BalancedInteractions (states.gatedTransitionLedger (key,Address.ofNat 0) (key,last) adds Addition.active edge) :=
    BalancedInteractions.of_perm closed (List.perm_append_comm ..)
  have endpoints := (states.gatedTransitionLedger_balanced_iff _ _ adds Addition.active edge (fun a m => (localRows a m).1)).mp stateBalance
  have requests := (paired.map (fun r : Charge (ZMod p) => Address.toNat r.2)).sum_eq
  have net := (endpoints.map (fun r : KeyAmount (ZMod p) => Address.toNat r.2)).sum_eq
  simp only [List.map_map,List.map_cons,List.sum_cons,Function.comp_def,edge,Addition.prior,Addition.next,Addition.receipt,
    Address.toNat_ofNat _ (by decide : 0 < 2^48),Nat.zero_add] at requests net
  have advance : (active.map fun a => Address.toNat a.sum.result) =
      active.map fun a => Address.toNat a.sum.left + Address.toNat a.sum.right :=
    List.map_congr_left fun a m => (localRows a (List.mem_filter.mp m).1).2.2.2.2
  change (active.map fun a => Address.toNat a.sum.result).sum = _ at net
  rw [advance,List.sum_map_add] at net
  change activeReads work = (active.map fun a => Address.toNat a.sum.right).sum at requests
  change _ = Address.toNat last + (active.map fun a => Address.toNat a.sum.left).sum at net
  omega

/-- One physical terminal row binds its recorded value to the fixed resource ordinal
and ceiling and contributes exactly the two endpoint messages for that ordinal. -/
theorem terminal_at {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) (t : Table (ZMod p))
    (same : t.component = terminalComponent names limits fits) (checked : t.Constraints)
    (i : Fin n) (atRow : i.val < t.table.length) :
    let env := t.environment t.table[i.val]
    ∃ last, Spec limits[i.val] last ∧ t.component.operations.interactionValuesWith (stateChannel names).toRaw env =
      ends names (i.val : ZMod p) last := by
  let row := t.table[i.val]
  let env := t.environment row
  let input := valueFromOffset Terminal 0 env
  have fixed := t.fixed_rows_match
  rw [same] at fixed
  have holds := checked row (List.getElem_mem atRow)
  rw [same] at holds
  have loc := terminal_checked names limits fits env holds
  have fixedKey : input.1 = ((i.val : ZMod p),ceiling limits[i.val]) := by
    change (valueFromOffset Terminal 0 (t.environment t.table[i.val])).1 = _
    rw [Table.environment,valueFromOffset_fromArray]
    exact (terminal_fixed names limits fits i _ (fixed.2 i.val atRow)).trans (by simp [registry])
  change TerminalValid input at loc
  refine ⟨input.2.1,⟨loc.2.2.1,?_⟩,?_⟩
  · have le := loc.2.2.2
    rw [fixedKey] at le
    change Address.toNat input.2.1 ≤ Address.toNat (Address.ofNat (p := p) (min limits[i.val] (2^48-1))) at le
    rw [Address.toNat_ofNat _ (by omega)] at le
    omega
  · rw [same,terminal_states]
    change [(stateChannel names).pushedValue (input.1.1,Address.ofNat 0),(stateChannel names).pulledIfValue input.2.2 (input.1.1,input.2.1)] = _
    rw [fixedKey,loc.1]
    rfl

/-- Read the concrete terminal's verifier-fixed ordinal, checked upper bound and exact ledger. -/
theorem single_terminal (limit : ℕ) (t : Table (ZMod p))
    (same : t.component = terminalComponent names #v[limit] (by decide)) (checked : t.Constraints) :
    ∃ last, Spec limit last ∧ t.interactionsWith (stateChannel names).toRaw = ends names 0 last := by
  have fixed := t.fixed_rows_match
  rw [same] at fixed
  have height : t.table.length = 1 := fixed.1
  have positive : 0 < t.table.length := by omega
  let row := t.table[0]
  have one : t.table = [row] := by
    obtain ⟨r,only⟩ := List.length_eq_one_iff.mp height
    have atRow : row = r := by simp [row,only]
    exact atRow ▸ only
  obtain ⟨last,cap,ledger⟩ := terminal_at names #v[limit] (by decide) t same checked ⟨0,by decide⟩ positive
  refine ⟨last,cap,?_⟩
  rw [Table.interactionsWith,one,List.flatMap_singleton]
  simpa only [Fin.val_mk,Nat.cast_zero] using ledger

end SP1Clean.CumulativeBudget
