module

public import SP1Clean.Export.BootHintCuts
public import ToClean.Gadgets.TablePadding

/-! # Certifying the size and shape of the immutable node provider

The number of live nodes and the physical height are both private. A
padded table always contains at least one physical row. The reverse scan
ignores that row when there are no nodes.
-/

public section

open Clean

namespace SP1Clean.Export.BootHintShape
open Circuit Gadgets BootHintSpans BootHintCuts BootHintBalance

/-- Auxiliary columns at the same public capacity as the physical node table. -/
structure Bank (m : Nat) where
  /-- Real nodes before rounding the table height up. -/
  tags : Vector SP1Field m
  /-- Each row records its length and two offsets. -/
  spans : Vector (Span SP1Field) m

variable {n m : Nat}

/-- The adder relation can equivalently be supplied by polynomial evaluation. -/
@[expose] def Valid (add : AddressSum.Inputs SP1Field → Prop) (weights : Vector SP1Field (n+1))
    (flags : Vector SP1Field m) (bank : Bank m) : Prop :=
  TablePadding.Equations (flags, bank.tags) ∧
  Scan add bank.tags.toList bank.spans.toList ∧
  LogUpBalanced (ledger bank.tags.toList bank.spans.toList ++ marked weights)

/-- Characterization for the proof only. No length list is supplied to the checker. -/
@[expose] def Canonical (ns : List Nat) (flags : Vector SP1Field m) (bank : Bank m) : Prop :=
  ns.length ≤ m ∧
  (∀ i : Fin m, bank.tags[i.val] = if i.val < ns.length then 1 else 0) ∧
  2 ^ Nat.clog 2 ns.length ≤ m ∧
  (∀ i : Fin m, flags[i.val] = if i.val < 2 ^ Nat.clog 2 ns.length then 1 else 0) ∧
  bank.spans.toList = schedule (m - ns.length) ns.reverse

theorem valid_iff (flags : Vector SP1Field m) (bank : Bank m) (ns : List Nat) (room : total ns ≤ n)
    (small : n < 2^48) (weights : Vector SP1Field (n+1))
    (bits : weights = Vector.ofFn fun i => if i.val ∈ ByteChunks.cuts ns then 1 else 0) :
    Valid AddressSum.Spec weights flags bank ↔ Canonical ns flags bank := by
  rw [Valid, bits, TablePadding.equations_spec]
  constructor
  · rintro ⟨⟨k, fit, tags, bound, mask⟩, ok⟩
    rw [TablePadding.prefix_eq bank.tags fit tags] at ok
    obtain ⟨eq, shape⟩ := (checked_iff k (m-k) bank.spans.toList ns room small).mp ok
    subst k
    exact ⟨fit, tags, bound, mask, shape⟩
  · rintro ⟨fit, tags, bound, mask, shape⟩
    refine ⟨⟨ns.length, fit, tags, bound, mask⟩, ?_⟩
    rw [TablePadding.prefix_eq bank.tags fit tags]
    exact (checked_iff ns.length (m-ns.length) bank.spans.toList ns room small).mpr ⟨rfl, shape⟩

theorem canonical_iff (ns : List Nat) (flags : Vector SP1Field m) :
    (∃ bank, Canonical ns flags bank) ↔ 2 ^ Nat.clog 2 ns.length ≤ m ∧
      ∀ i : Fin m, flags[i.val] = if i.val < 2 ^ Nat.clog 2 ns.length then 1 else 0 := by
  constructor
  · rintro ⟨_, _, _, bound, mask, _⟩
    exact ⟨bound, mask⟩
  · rintro ⟨bound, mask⟩
    have fit : ns.length ≤ m := (Nat.le_pow_clog (by decide : 1 < 2) _).trans bound
    let ss := schedule (m - ns.length) ns.reverse
    have len : ss.length = m := by simp [ss, fit]
    refine ⟨⟨Vector.ofFn (fun i => if i.val < ns.length then 1 else 0),
      ⟨ss.toArray, by simpa using len⟩⟩, fit, ?_, bound, mask, List.toList_toArray⟩
    intro i
    simp

/-- A live position carries the corresponding byte count in native pointer order. -/
theorem length_at {ns : List Nat} {flags : Vector SP1Field m} {bank : Bank m}
    (ok : Canonical ns flags bank) (i : Fin m) (h : i.val < ns.length) :
    bank.spans[i.val].bytes = Address.ofNat (ns.reverse[i.val]'(by simpa using h)) := by
  have get (pad : Nat) (ks : List Nat) (j : Nat) (hj : j < ks.length) :
      ((schedule pad ks)[j]'(by rw [schedule_length]; omega)).bytes = Address.ofNat ks[j] := by
    induction ks generalizing j with
    | nil => simp at hj
    | cons k ks ih =>
      cases j with
      | zero => rfl
      | succ j => exact ih _ (Nat.lt_of_succ_lt_succ hj)
  rw [← Vector.getElem_toList (show i.val < bank.spans.toList.length by simp)]
  simp only [ok.2.2.2.2]
  apply get

/-- Positions after the last node have zero length, including occupied padding. -/
theorem blank_at {ns : List Nat} {flags : Vector SP1Field m} {bank : Bank m}
    (ok : Canonical ns flags bank) (i : Fin m) (h : ns.length ≤ i.val) :
    bank.spans[i.val] = blank := by
  have get (pad : Nat) (ks : List Nat) (j : Nat) (hj : ks.length ≤ j)
      (inside : j < (schedule pad ks).length) : (schedule pad ks)[j] = blank := by
    induction ks generalizing j with
    | nil => simp [schedule]
    | cons k ks ih =>
      cases j with
      | zero => simp at hj
      | succ j => exact ih _ (Nat.le_of_succ_le_succ hj) (Nat.lt_of_succ_lt_succ inside)
  rw [← Vector.getElem_toList (show i.val < bank.spans.toList.length by simp)]
  simp only [ok.2.2.2.2]
  apply get
  simpa using h

end SP1Clean.Export.BootHintShape
