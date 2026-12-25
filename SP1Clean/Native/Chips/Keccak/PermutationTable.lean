module

public import SP1Clean.Native.Chips.Keccak.Chain
public import ToClean.Air.UnitBalance

/-! # Soundness and constructive completeness of a complete Keccak permutation table

One controller opens a call at index zero and closes it at index 24. Physical rows may
appear in any order and include any number of valid zero-multiplicity padding rows.
-/

@[expose] public section

open Clean

namespace SP1Clean.Native.Keccak.Permute
open Specs.Keccak256
variable {p : ℕ} [Fact p.Prime] [large : Fact (2 ^ 16 < p)]

/-- Encode a controller boundary with its clock, buffer address, round index and state. -/
def endpoint (hi lo : F p) (ptr : Vector (F p) 3) (n : ℕ) (state : Lanes) : Message (F p) :=
  ⟨hi, lo, ptr, n, limbColumns state⟩

/-- The row contracts and exact multiplicities on the single call's Keccak bus. -/
def TableSpec (rows : Multiset (Inputs (F p))) (hi lo : F p) (ptr : Vector (F p) 3)
    (initial result : Lanes) : Prop :=
  (∀ row ∈ rows, Spec row) ∧
    let live := rows.filter (fun row => row.isReal = 1)
    {endpoint hi lo ptr 0 initial} + live.map outgoing =
      {endpoint hi lo ptr 24 result} + live.map incoming

theorem table_sound {rows : Multiset (Inputs (F p))} {hi lo : F p} {ptr : Vector (F p) 3}
    {initial result : Lanes} (h : TableSpec rows hi lo ptr initial result) :
    result = Semantics.Keccak.permute initial := by
  obtain ⟨valid, paid⟩ := h
  have same := terminal_balance _ _ (rows.filter (fun row => row.isReal = 1)) (fun row inside => by
    have entry := Multiset.mem_filter.mp inside
    exact ⟨valid row entry.1, entry.2⟩) paid
  have endpoints := Multiset.singleton_inj.mp (by simpa only [Multiset.map_singleton] using same)
  simp only [endpoint, Nat.cast_zero, Nat.cast_ofNat, terminal_zero, terminal_twentyFour, decode_limbs] at endpoints
  exact (congrArg (fun tuple => tuple.2.2.2) endpoints).symm.trans (Semantics.Keccak.permute_eq initial).symm

theorem table_complete (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) :
    TableSpec ↑(List.ofFn (chain initial hi lo ptr)) hi lo ptr initial (Semantics.Keccak.permute initial) := by
  let rows : Multiset (Inputs (F p)) := ↑(List.ofFn (chain initial hi lo ptr))
  have mem {row} (inside : row ∈ rows) : ∃ r, row = chain initial hi lo ptr r := by
    change row ∈ List.ofFn _ at inside
    obtain ⟨r, eq⟩ := List.mem_ofFn.mp inside
    exact ⟨r, eq.symm⟩
  refine ⟨fun row inside => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := mem inside
    exact chain_spec initial hi lo ptr r
  · have allLive : rows.filter (fun row => row.isReal = 1) = rows := by
      apply Multiset.filter_eq_self.mpr
      intro row inside
      obtain ⟨r, rfl⟩ := mem inside
      rfl
    change _ + (rows.filter _).map outgoing = _ + (rows.filter _).map incoming
    rw [allLive]
    simpa only [boundary, stateAt_zero, stateAt_last, endpoint] using chain_balance initial hi lo ptr

theorem table_iff (initial result : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) :
    (∃ rows, TableSpec rows hi lo ptr initial result) ↔ result = Semantics.Keccak.permute initial := by
  constructor
  · rintro ⟨rows, valid⟩
    exact table_sound valid
  · rintro rfl
    exact ⟨_, table_complete ..⟩

/-- All channel occurrences of one call, including both zero-weight interactions on each padding row. -/
def callLedger (start stop : Message (F p)) (rows : List (Inputs (F p))) : List (Interaction (F p)) :=
  channel.gatedTransitionLedger start stop rows Inputs.isReal fun r => (incoming r, outgoing r)

omit large in
theorem callLedger_length (start stop : Message (F p)) (rows : List (Inputs (F p))) :
    (callLedger start stop rows).length = 2 * (rows.length + 1) :=
  Channel.gatedTransitionLedger_length ..

omit large in
/-- Abstract balance of the physical Boolean interactions gives exactly the typed row multiset equation. -/
theorem callLedger_balanced_iff (start stop : Message (F p)) (rows : List (Inputs (F p)))
    (valid : ∀ r ∈ rows, Spec r) :
    BalancedInteractions (callLedger start stop rows) ↔
      let live := (rows : Multiset _).filter (fun r => r.isReal = 1)
      {start} + live.map outgoing = {stop} + live.map incoming := by
  rw [callLedger, Channel.gatedTransitionLedger_balanced_iff _ _ _ _ _ _ (fun r hr => (valid r hr).1)]
  simp only [Multiset.filter_coe, Multiset.map_coe, Multiset.singleton_add, Multiset.cons_coe, Multiset.coe_eq_coe]
  rw [Subsingleton.elim (FiniteField.instDecidableEq (F := F p)) (@instDecidableEqF p)]

/-- LogUp checks the full physical count before recovering the permutation at the two endpoints. -/
theorem logUp_sound {initial result : Lanes} {hi lo : F p} {ptr : Vector (F p) 3}
    (rows : List (Inputs (F p))) (valid : ∀ r ∈ rows, Spec r)
    (fits : (Balance.logUp (F := F p)).fits (2 * (rows.length + 1)))
    (paid : LogUpBalanced (callLedger (endpoint hi lo ptr 0 initial) (endpoint hi lo ptr 24 result) rows)) :
    result = Semantics.Keccak.permute initial := by
  apply table_sound (rows := ↑rows) (hi := hi) (lo := lo) (ptr := ptr)
  refine ⟨valid, (callLedger_balanced_iff _ _ rows valid).mp ?_⟩
  exact Balance.logUp.balancedInteractions_of_balanced _ (by rwa [callLedger_length]) paid

/-- The 24-row witness balances the signed field interactions and fits the verifier's count bound. -/
theorem logUp_complete (initial : Lanes) (hi lo : F p) (ptr : Vector (F p) 3) :
    let rows := List.ofFn (chain initial hi lo ptr)
    let ledger := callLedger (endpoint hi lo ptr 0 initial) (endpoint hi lo ptr 24 (Semantics.Keccak.permute initial)) rows
    (Balance.logUp (F := F p)).fits ledger.length ∧ LogUpBalanced ledger := by
  intro rows ledger
  have tab := table_complete initial hi lo ptr
  have balance := (callLedger_balanced_iff _ _ rows tab.1).mpr tab.2
  constructor
  · apply decide_eq_true
    simp only [ledger, callLedger_length, rows, List.length_ofFn, ComputableRingChar.char_eq, ZMod.ringChar_zmod_n]
    have := large.out
    omega
  · apply balance.logUp_of_isBool
    intro interaction mem
    simp only [callLedger, Channel.gatedTransitionLedger, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap] at mem
    rcases mem with (rfl | rfl) | ⟨row, listed, rfl | rfl⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact (tab.1 row listed).1
    · exact (tab.1 row listed).1

end SP1Clean.Native.Keccak.Permute
