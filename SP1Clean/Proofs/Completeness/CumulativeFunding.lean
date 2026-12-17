module

public import SP1Clean.Proofs.Operations.CumulativeFunding
public import SP1Clean.Proofs.Completeness.CumulativeTables

/-! # Funding the canonical shared accumulator witness

The stamped request bus retains every duplicate and disabled occurrence. The shared
state bus is funded by the exact nonwrapping chain, including the empty-work case.
Both balances below are raw signed field equations on the actual padded rows.
-/

public section

open Clean hiding Table

namespace SP1Clean.CumulativeBudget
open Circuit Air.Flat
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)

/-- Physical addition inputs with precisely the spare inactive rows of the source table. -/
@[expose] def filled (key : ZMod p) (work : List (Stamped p)) (pad : ℕ) : List (Addition (ZMod p)) :=
  additions key 0 work ++ List.replicate pad padding

private theorem live_filled (key : ZMod p) (work : List (Stamped p)) (pad : ℕ) (width : (work.map Prod.snd).sum < 2^48) :
    let rows := filled key work pad
    (∀ r ∈ rows, IsBool r.active) ∧ (rows.filter (fun r => decide (r.active = 1))) = additions key 0 work := by
  have live := (additions_paid key 0 work (by simpa)).1
  refine ⟨?_,?_⟩
  · intro r m
    rcases List.mem_append.mp m with a | b
    · exact Or.inr (live _ a).1
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp b
      exact Or.inl rfl
  · rw [filled,List.filter_append,List.filter_eq_self.mpr (fun r m => decide_eq_true (live r m).1)]
    simp [padding]

omit [Fact (2^17 < p)] in
private theorem charge_bool (work : List (Source p)) (rows : List (Addition (ZMod p))) (bits : ∀ r ∈ work, IsBool r.2)
    (localRows : ∀ a ∈ rows, IsBool a.active) : ∀ i ∈ charged names work rows, IsBool i.mult := by
  intro i m
  rcases List.mem_append.mp m with src | debit
  · obtain ⟨r,hit,rfl⟩ := List.mem_map.mp src
    exact bits _ hit
  · obtain ⟨r,hit,rfl⟩ := List.mem_map.mp debit
    exact localRows _ hit

omit [Fact (2^17 < p)] in
private theorem state_bool (key : ZMod p) (last : fields 3 (ZMod p)) (rows : List (Addition (ZMod p)))
    (bits : ∀ a ∈ rows, IsBool a.active) : ∀ i ∈ steps names rows ++ ends names key last, IsBool i.mult := by
  intro i m
  rcases List.mem_append.mp m with moves | endRows
  · obtain ⟨a,hit,m⟩ := List.mem_flatMap.mp moves
    rcases List.mem_cons.mp m with rfl | rest
    · exact bits _ hit
    · obtain rfl := List.mem_singleton.mp rest
      exact bits _ hit
  · rcases List.mem_cons.mp endRows with rfl | rest
    · exact Or.inr rfl
    · obtain rfl := List.mem_singleton.mp rest
      exact Or.inr rfl

/-- Both shared channels are genuinely funded for a complete physical inventory. -/
theorem canonical_funding (key : ZMod p) (work : List (Stamped p)) (pad : ℕ) (source : List (Source p))
    (bits : ∀ r ∈ source, IsBool r.2) (width : (work.map Prod.snd).sum < 2^48)
    (issued : ((source.filter fun r => decide (r.2 = 1)).map Prod.fst) = work.map fun r => ((key,r.1),Address.ofNat r.2)) :
    LogUpBalanced (charged names source (filled key work pad)) ∧
      LogUpBalanced (steps names (filled key work pad) ++ ends names key (Address.ofNat (work.map Prod.snd).sum)) := by
  let live := additions key 0 work
  let rows := filled key work pad
  let total := (work.map Prod.snd).sum
  let charge := chargeChannel (p := p) names
  let state := stateChannel (p := p) names
  obtain ⟨acts,trim⟩ := live_filled key work pad width
  obtain ⟨_,receipts,chain⟩ := additions_paid key 0 work (by simpa)
  have paid : ((source.filter fun r => decide (r.2 = 1)).map Prod.fst) = live.map Addition.receipt := issued.trans receipts.symm
  have all : BalancedInteractions (charged names source rows) := by
    apply BalancedInteractions.filter_nonzero_iff.mp
    unfold charged
    rw [List.filter_append,charge.pushedIfValues_filter_nonzero source Prod.snd Prod.fst bits,
      charge.pulledIfValues_filter_nonzero rows Addition.active Addition.receipt acts,trim]
    have matched := (charge.balanced_unit_iff _ _).mpr (List.Perm.of_eq paid)
    simpa only [List.map_map,Function.comp_def] using matched
  let edge := fun a : Addition (ZMod p) => (a.prior,a.next)
  have closed : BalancedInteractions (state.gatedTransitionLedger (key,Address.ofNat 0) (key,Address.ofNat total) rows Addition.active edge) := by
    apply (state.gatedTransitionLedger_balanced_iff _ _ rows Addition.active edge acts).mpr
    rw [trim]
    change ((key,Address.ofNat 0) :: live.map Addition.next).Perm ((key,Address.ofNat total) :: live.map Addition.prior)
    rw [Nat.zero_add] at chain
    exact chain ▸ List.perm_append_singleton _ _
  exact ⟨all.logUp_of_isBool (charge_bool names source rows bits acts),
    (BalancedInteractions.of_perm closed (List.perm_append_comm ..)).logUp_of_isBool (state_bool names key _ rows acts)⟩

/-- The complete charge and state ledgers of the actual generated demand table. -/
theorem additionTable_ledgers (distinct : names.charges ≠ names.totals) (key : ZMod p) (work : List (Stamped p))
    (height : ℕ) (enough : work.length ≤ height) (fits : height ≤ UInt64.size) (data : ProverData (ZMod p)) :
    let t := additionTable names key work height enough fits data
    let rows := filled key work (height-work.length)
    t.interactionsWith (chargeChannel names).toRaw = rows.map (fun r => (chargeChannel names).pulledIfValue r.active r.receipt) ∧
    t.interactionsWith (stateChannel names).toRaw = steps names rows := by
  let rows := filled key work (height-work.length)
  have bound : rows.length ≤ UInt64.size := by
    simp only [rows,filled,List.length_append,additions_length,List.length_replicate]
    omega
  constructor
  · rw [List.map_eq_flatMap]
    exact Table.ofInputs_ledger (additionComponent names) rows data bound (fun _ => trivial) _ (fun r => [(chargeChannel names).pulledIfValue r.active r.receipt])
      (addition_charge names distinct)
  · exact Table.ofInputs_ledger (additionComponent names) rows data bound (fun _ => trivial) _ (fun r =>
      [(stateChannel names).pulledIfValue r.active r.prior,(stateChannel names).pushedIfValue r.active r.next]) (addition_states names distinct)

/-- The physical fixed-prefix row closes exactly the privately compiled sum. -/
theorem terminalTable_states (limit total : ℕ) (data : ProverData (ZMod p)) :
    (terminalTable names #v[limit] #v[total] (by decide) data).interactionsWith (stateChannel names).toRaw =
      ends names 0 (Address.ofNat total) := by
  let c := terminalComponent (p := p) names #v[limit] (by decide)
  let rs := terminalInputs (p := p) #v[limit] #v[total]
  let own := c.inputData rs data
  have exactRow (r : Terminal (ZMod p)) (own : ProverData (ZMod p)) :
      let c := terminalComponent names #v[limit] (by decide)
      c.operations.interactionValuesWith (stateChannel names).toRaw (Environment.fromArray (c.buildRow r own (.empty _)) own) =
        [(stateChannel names).pushedValue (r.1.1,Address.ofNat 0),(stateChannel names).pulledIfValue r.2.2 (r.1.1,r.2.1)] := by
    intro c
    rw [terminal_states]
    have row := c.rowInput_buildRow r own own (.empty _)
    change valueFromOffset Terminal 0 _ = r at row
    rw [row]
  change (rs.map (fun r => c.buildRow r own (.empty _))).flatMap (fun row => c.operations.interactionValuesWith (stateChannel names).toRaw (Environment.fromArray row own)) = _
  have singleton : rs = [((0,ceiling limit),Address.ofNat total,1)] := by
    simp [rs,terminalInputs,registry,List.ofFn_succ]
  rw [singleton]
  exact (List.append_nil _).trans (exactRow ((0,ceiling limit),Address.ofNat total,1) own)

end SP1Clean.CumulativeBudget
