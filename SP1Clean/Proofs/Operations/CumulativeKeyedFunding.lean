module

public import SP1Clean.Proofs.Operations.CumulativeFunding
import Mathlib.Tactic.IntervalCases
import ToClean.Air.MessageFilter

/-! # Independent resource totals in a shared cumulative ledger

Restricting the full charge and state multisets by their typed key retains every active
and padding occurrence at that key. Each selected terminal consequently funds exactly
its own source work. The fixed terminal table supplies its actual keys and ceilings.
-/

public section

open Clean hiding Table

namespace SP1Clean.CumulativeBudget
open Circuit Air.Flat
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] (names : Names)

private def chargeKey (k : ZMod p) (r : Charge (ZMod p)) : Bool := decide (r.1.1 = k)
private def amountKey (k : ZMod p) (r : KeyAmount (ZMod p)) : Bool := decide (r.1 = k)

private theorem selected_charges (k : ZMod p) (work : List (Source p)) (adds : List (Addition (ZMod p))) :
    (charged names work adds).filter (fun i => ProvableType.selectMessage (chargeKey k) i.msg) =
      charged names (work.filter (fun r => decide (r.1.1.1 = k))) (adds.filter (fun a => decide (a.key = k))) := by
  unfold charged
  simp only [List.filter_append,List.filter_map,Function.comp_def]
  congr 2
  · apply List.filter_congr
    intro r _
    exact ProvableType.selectMessage_toElements _ _
  · apply List.filter_congr
    intro a _
    exact ProvableType.selectMessage_toElements _ _

private theorem selected_states (k : ZMod p) (adds : List (Addition (ZMod p))) :
    (steps names adds).filter (fun i => ProvableType.selectMessage (amountKey k) i.msg) =
      steps names (adds.filter fun a => decide (a.key = k)) := by
  apply Eq.symm
  apply selectedRows_interactions
  intro a _ i member
  rcases List.mem_cons.mp member with eq | rest
  · rw [eq]; exact ProvableType.selectMessage_toElements _ _
  · rw [List.mem_singleton.mp rest]; exact ProvableType.selectMessage_toElements _ _

private theorem selected_ends (k : ZMod p) (terminals : List (KeyAmount (ZMod p))) :
    (terminals.flatMap (fun t => ends names t.1 t.2)).filter (fun i => ProvableType.selectMessage (amountKey k) i.msg) =
      (terminals.filter (amountKey k)).flatMap (fun t => ends names t.1 t.2) := by
  apply Eq.symm
  apply selectedRows_interactions
  intro t _ i member
  rcases List.mem_cons.mp member with eq | rest
  · rw [eq]; exact ProvableType.selectMessage_toElements _ _
  · rw [List.mem_singleton.mp rest]; exact ProvableType.selectMessage_toElements _ _

/-- One registered terminal determines the total charge under its key, irrespective of
the other registered keys or of activity-zero rows bearing an unregistered key. -/
theorem charged_total_at [Fact (2^17 < p)] (key : ZMod p) (last : fields 3 (ZMod p)) (work : List (Source p)) (adds : List (Addition (ZMod p)))
    (terminals : List (KeyAmount (ZMod p))) (only : terminals.filter (fun t => decide (t.1 = key)) = [(key,last)])
    (bits : ∀ r ∈ work, IsBool r.2) (localRows : ∀ a ∈ adds, IsBool a.active ∧ AddressSum.Spec a.sum)
    (paid : BalancedInteractions (charged names work adds))
    (closed : BalancedInteractions (steps names adds ++ terminals.flatMap (fun t => ends names t.1 t.2))) :
    activeReads (work.filter fun r => decide (r.1.1.1 = key)) = Address.toNat last := by
  have charges := paid.filter_messages (ProvableType.selectMessage (chargeKey key))
  rw [selected_charges] at charges
  have states := closed.filter_messages (ProvableType.selectMessage (amountKey key))
  rw [List.filter_append,selected_states,selected_ends,show terminals.filter (amountKey key) = _ from only] at states
  simp only [List.flatMap_singleton] at states
  exact charged_total names key last _ _ (fun r m => bits r (List.mem_filter.mp m).1)
    (fun a m => localRows a (List.mem_filter.mp m).1) charges states

/-- The number of enabled sources cannot exceed the shared addition-table height. -/
theorem active_source_count_le (work : List (Source p)) (adds : List (Addition (ZMod p)))
    (bits : ∀ r ∈ work, IsBool r.2) (localBits : ∀ a ∈ adds, IsBool a.active)
    (paid : BalancedInteractions (charged names work adds)) :
    (work.filter fun r => decide (r.2 = 1)).length ≤ adds.length := by
  have same := ((chargeChannel names).gated_perm_of_balanced work Prod.snd Prod.fst adds Addition.active Addition.receipt
    bits localBits paid).length_eq
  simp only [List.length_map] at same
  exact same.le.trans (List.length_filter_le ..)

private theorem both_keys {α : Type*} (key : α → ZMod p) (xs ys : List α) (zero : ∀ x ∈ xs, key x = 0)
    (one : ∀ y ∈ ys, key y = 1) :
    (xs ++ ys).filter (fun x => decide (key x = 0)) = xs ∧ (xs ++ ys).filter (fun x => decide (key x = 1)) = ys := by
  have zeros (k : ZMod p) : xs.filter (fun x => decide (key x = k)) = xs.filter (fun _ => decide (0 = k)) :=
    List.filter_congr fun x mem => by rw [zero x mem]
  have ones (k : ZMod p) : ys.filter (fun x => decide (key x = k)) = ys.filter (fun _ => decide (1 = k)) :=
    List.filter_congr fun x mem => by rw [one x mem]
  simp [List.filter_append,zeros,ones]

/-- Independent terminals at keys zero and one recover both actual source totals from
one addition table and the complete signed charge and state inventories. -/
theorem two_charged_totals [Fact (2^17 < p)] (a b : fields 3 (ZMod p)) (work₀ work₁ : List (Source p)) (adds : List (Addition (ZMod p)))
    (bits₀ : ∀ r ∈ work₀, IsBool r.2) (bits₁ : ∀ r ∈ work₁, IsBool r.2)
    (key₀ : ∀ r ∈ work₀, r.1.1.1 = 0) (key₁ : ∀ r ∈ work₁, r.1.1.1 = 1)
    (localRows : ∀ r ∈ adds, IsBool r.active ∧ AddressSum.Spec r.sum)
    (paid : BalancedInteractions (charged names (work₀ ++ work₁) adds))
    (closed : BalancedInteractions (steps names adds ++ (ends names 0 a ++ ends names 1 b))) :
    activeReads work₀ = Address.toNat a ∧ activeReads work₁ = Address.toNat b := by
  let terminals : List (KeyAmount (ZMod p)) := [(0,a),(1,b)]
  have bits (r) (member : r ∈ work₀ ++ work₁) := (List.mem_append.mp member).elim (bits₀ r) (bits₁ r)
  have state : BalancedInteractions (steps names adds ++ terminals.flatMap (fun t => ends names t.1 t.2)) := by
    simpa only [terminals,List.flatMap_cons,List.flatMap_nil,List.append_nil] using closed
  have both := both_keys (fun r : Source p => r.1.1.1) work₀ work₁ key₀ key₁
  have first := charged_total_at names 0 a _ adds terminals (by simp [terminals]) bits localRows paid state
  have second := charged_total_at names 1 b _ adds terminals (by simp [terminals]) bits localRows paid state
  exact ⟨both.1 ▸ first,both.2 ▸ second⟩

variable [Fact (2^17 < p)]

/-- The two actual fixed terminal rows publish precisely their registered endpoints
and constrain their own independent public natural ceilings. -/
theorem two_terminals (first second : ℕ) (t : Table (ZMod p))
    (same : t.component = terminalComponent names #v[first,second] (by decide)) (checked : t.Constraints) :
    ∃ a b, Spec first a ∧ Spec second b ∧ t.interactionsWith (stateChannel names).toRaw =
      ends names 0 a ++ ends names 1 b := by
  have fixed := t.fixed_rows_match
  rw [same] at fixed
  have height : t.table.length = 2 := fixed.1
  have zero : 0 < t.table.length := by omega
  have one : 1 < t.table.length := by omega
  let r₀ := t.table[0]
  let r₁ := t.table[1]
  have rows : t.table = [r₀,r₁] := by
    apply List.ext_getElem (by simpa only [List.length_cons,List.length_nil] using height)
    intro i hi _
    have small : i < 2 := height ▸ hi
    interval_cases i <;> rfl
  obtain ⟨a,cap₀,stop₀⟩ := terminal_at names #v[first,second] (by decide) t same checked ⟨0,by decide⟩ zero
  obtain ⟨b,cap₁,stop₁⟩ := terminal_at names #v[first,second] (by decide) t same checked ⟨1,by decide⟩ one
  refine ⟨a,b,cap₀,cap₁,?_⟩
  rw [Table.interactionsWith,rows]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simpa only [r₀,r₁,Fin.val_mk,Nat.cast_zero,Nat.cast_one] using
    congrArg₂ (fun x y : List (Interaction (ZMod p)) => x ++ y) stop₀ stop₁

end SP1Clean.CumulativeBudget
