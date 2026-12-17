module

public import SP1Clean.Proofs.Completeness.CumulativeFunding
import ToClean.Air.MessageFilter

/-! # Canonical two-resource cumulative rows

The two running totals start at zero independently. All actual charges share one demand
table, padded once at its combined height. The preallocated terminal table has exactly
two rows at the public read-byte and padded-write-word ceilings.
-/

public section

open Clean hiding Table

namespace SP1Clean.CumulativeBudget
open Circuit Air.Flat WitnessGeneration
attribute [local instance 2000] FiniteField.instDecidableEq
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] (names : Names)

/-- Decode the actual source stamps and amounts after selecting enabled rows. -/
@[expose] def sourceStamps (work : List (Source p)) : List (Stamped p) :=
  (work.filter fun r => decide (r.2 = 1)).map fun r => (r.1.1.2,Address.toNat r.1.2)

omit [Fact (2^17 < p)] in
theorem sourceStamps_sum (work : List (Source p)) : ((sourceStamps work).map Prod.snd).sum = activeReads work := by
  simp only [sourceStamps,List.map_map,Function.comp_def,activeReads]

/-- Canonical per-key normalization preserves the complete enabled source messages. -/
theorem sourceStamps_receipts (key : ZMod p) (work : List (Source p))
    (marked : ∀ w ∈ work, w.1.1.1 = key) (bounded : ∀ w ∈ work, w.2 = 1 → Address.Bounded w.1.2) :
    ((work.filter fun w => decide (w.2 = 1)).map Prod.fst) = (sourceStamps work).map (fun r => ((key,r.1),Address.ofNat r.2)) := by
  simp only [sourceStamps,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro w mem
  have h := List.mem_filter.mp mem
  rw [Address.ofNat_toNat (bounded w h.1 (of_decide_eq_true h.2)),← marked w h.1]

/-- One physical height, with the spare cells following both complete active sequences. -/
@[expose] def hostAdditionRows (reads writes : List (Stamped p)) : List (Addition (ZMod p)) :=
  filled 0 reads 0 ++ filled 1 writes (demandHeight (reads.length + writes.length) - (reads.length + writes.length))

omit [Fact (2^17 < p)] in
theorem hostAdditionRows_length (reads writes : List (Stamped p)) :
    (hostAdditionRows reads writes).length = demandHeight (reads.length + writes.length) := by
  simp only [hostAdditionRows,filled,List.length_append,additions_length,List.length_replicate,Nat.add_zero]
  have := (WitnessGeneration.demandHeight_bounds (reads.length + writes.length)).1
  omega

/-- Compile the complete merged addition demand at its own physical height. -/
@[expose] def hostAdditionTable (reads writes : List (Stamped p)) (data : ProverData (ZMod p))
    (bound : demandHeight (reads.length + writes.length) ≤ UInt64.size) : Table (ZMod p) :=
  Table.ofInputs (additionComponent names) (hostAdditionRows reads writes) data
    ((hostAdditionRows_length reads writes).trans_le bound) (fun _ => trivial)

theorem hostAdditionTable_valid (reads writes : List (Stamped p)) (data : ProverData (ZMod p)) (bound)
    (readWidth : (reads.map Prod.snd).sum < 2^48) (writeWidth : (writes.map Prod.snd).sum < 2^48) :
    (hostAdditionTable names reads writes data bound).Constraints ∧ (hostAdditionTable names reads writes data bound).Guarantees := by
  apply Table.ofInputs_valid
  have valid (key : ZMod p) (work : List (Stamped p)) (pad : ℕ) (width : (work.map Prod.snd).sum < 2^48) :
      ∀ a ∈ filled key work pad, IsBool a.active ∧ AddressSum.Spec a.sum := by
    intro a m
    rcases List.mem_append.mp m with live | off
    · obtain ⟨one,sum⟩ := (additions_paid key 0 work (by simpa)).1 a live
      exact ⟨Or.inr one,sum⟩
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp off
      exact ⟨Or.inl rfl,AddressSum.spec_ofNat 0 0 (by decide)⟩
  intro a member
  exact (List.mem_append.mp member).elim (valid 0 reads 0 readWidth a) (valid 1 writes _ writeWidth a)

theorem hostAdditionTable_ledgers (distinct : names.charges ≠ names.totals) (reads writes : List (Stamped p)) (data : ProverData (ZMod p)) (bound) :
    let ts := hostAdditionTable names reads writes data bound
    let rs := hostAdditionRows reads writes
    ts.interactionsWith (chargeChannel names).toRaw = rs.map (fun r => (chargeChannel names).pulledIfValue r.active r.receipt) ∧
    ts.interactionsWith (stateChannel names).toRaw = steps names rs := by
  let rs := hostAdditionRows reads writes
  have fits := (hostAdditionRows_length reads writes).trans_le bound
  constructor
  · rw [List.map_eq_flatMap]
    exact Table.ofInputs_ledger (additionComponent names) rs data fits (fun _ => trivial) _ _ (addition_charge names distinct)
  · exact Table.ofInputs_ledger (additionComponent names) rs data fits (fun _ => trivial) _ _ (addition_states names distinct)

/-- Each preallocated physical row contributes its own origin and total. -/
theorem hostTerminal_ledger (readLimit writeLimit reads writes : ℕ) (data : ProverData (ZMod p)) :
    (terminalTable names #v[readLimit,writeLimit] #v[reads,writes] (by decide) data).interactionsWith (stateChannel names).toRaw =
      ends names 0 (Address.ofNat reads) ++ ends names 1 (Address.ofNat writes) := by
  let c := terminalComponent (p := p) names #v[readLimit,writeLimit] (by decide)
  let rs := terminalInputs (p := p) #v[readLimit,writeLimit] #v[reads,writes]
  let own := c.inputData rs data
  have exactRow (r : Terminal (ZMod p)) : c.operations.interactionValuesWith (stateChannel names).toRaw (Environment.fromArray (c.buildRow r own (.empty _)) own) =
        [(stateChannel names).pushedValue (r.1.1,Address.ofNat 0),(stateChannel names).pulledIfValue r.2.2 (r.1.1,r.2.1)] := by
    rw [terminal_states]
    have row := c.rowInput_buildRow r own own (.empty _)
    change valueFromOffset Terminal 0 _ = r at row
    rw [row]
  change (rs.map (fun r => c.buildRow r own (.empty _))).flatMap (fun row => c.operations.interactionValuesWith (stateChannel names).toRaw (Environment.fromArray row own)) = _
  have ordered : rs = [((0,ceiling readLimit),Address.ofNat reads,1),((1,ceiling writeLimit),Address.ofNat writes,1)] := by
    simp [rs,terminalInputs,registry,List.ofFn_succ]
  rw [ordered]
  let r₀ : Terminal (ZMod p) := ((0,ceiling readLimit),Address.ofNat reads,1)
  let r₁ : Terminal (ZMod p) := ((1,ceiling writeLimit),Address.ofNat writes,1)
  let ledger (r : Terminal (ZMod p)) := c.operations.interactionValuesWith (stateChannel names).toRaw (Environment.fromArray (c.buildRow r own (.empty _)) own)
  change ledger r₀ ++ (ledger r₁ ++ []) = _
  rw [List.append_nil,show ledger r₀ = _ from exactRow r₀,show ledger r₁ = _ from exactRow r₁]
  rfl

/-- The two source inventories fund every compiled row of the same addition table and
both terminal rows, retaining repeated charges and the original disabled receipts. -/
theorem host_funding (reads writes : List (Source p))
    (bits₀ : ∀ r ∈ reads, IsBool r.2) (bits₁ : ∀ r ∈ writes, IsBool r.2)
    (key₀ : ∀ r ∈ reads, r.1.1.1 = 0) (key₁ : ∀ r ∈ writes, r.1.1.1 = 1)
    (bounded₀ : ∀ r ∈ reads, r.2 = 1 → Address.Bounded r.1.2) (bounded₁ : ∀ r ∈ writes, r.2 = 1 → Address.Bounded r.1.2)
    (width₀ : activeReads reads < 2^48) (width₁ : activeReads writes < 2^48) :
    let rows := hostAdditionRows (sourceStamps reads) (sourceStamps writes)
    LogUpBalanced (charged names (writes ++ reads) rows) ∧
      LogUpBalanced (steps names rows ++ (ends names 0 (Address.ofNat (activeReads reads)) ++ ends names 1 (Address.ofNat (activeReads writes)))) := by
  let r := sourceStamps reads
  let w := sourceStamps writes
  let pad := demandHeight (r.length + w.length) - (r.length + w.length)
  have read := canonical_funding names 0 r 0 reads bits₀ ((sourceStamps_sum reads).trans_lt width₀) (sourceStamps_receipts 0 reads key₀ bounded₀)
  have write := canonical_funding names 1 w pad writes bits₁ ((sourceStamps_sum writes).trans_lt width₁) (sourceStamps_receipts 1 writes key₁ bounded₁)
  rw [show (r.map Prod.snd).sum = _ from sourceStamps_sum reads] at read
  rw [show (w.map Prod.snd).sum = _ from sourceStamps_sum writes] at write
  constructor
  · intro msg
    have readPaid := read.1 msg
    have writePaid := write.1 msg
    simp only [charged,hostAdditionRows,List.map_append,balanceOf_append] at readPaid writePaid ⊢
    change _ + _ = 0
    change _ + balanceOf ((filled 0 r 0).map _) msg = 0 at readPaid
    change _ + balanceOf ((filled 1 w pad).map _) msg = 0 at writePaid
    dsimp only [r,w,pad] at readPaid writePaid
    linear_combination readPaid + writePaid
  · intro msg
    have readClosed := read.2 msg
    have writeClosed := write.2 msg
    simp only [steps,hostAdditionRows,List.flatMap_append,balanceOf_append] at readClosed writeClosed ⊢
    dsimp only [r,w,pad] at readClosed writeClosed
    linear_combination readClosed + writeClosed

end SP1Clean.CumulativeBudget
