module

public import Clean.Air.Balance
public import Clean.Air.WitnessGeneration.Tally
public import Std.Data.HashMap.Lemmas

/-! # Executable channel balance by complete message

Clean's demand tally counts integer requests. A submitted LogUp ledger can carry arbitrary
field weights. This verifier accumulates those weights in the field, keeping the physical
count independent of cancellation. It belongs beside Clean's balance predicate.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat

variable {F : Type} [FiniteField F]

/-- One channel's physical count and signed field total at each distinct payload. -/
structure ChannelTotals (F : Type) [FiniteField F] where
  /-- Number of physical occurrences, including zero weights. -/
  count : ℕ := 0
  /-- Signed field sum per full payload. An absent key has weight zero. -/
  totals : Std.HashMap (Array F) F := ∅

namespace ChannelTotals

/-- Record every occurrence, including disabled interactions. -/
def add (s : ChannelTotals F) (i : Interaction F) : ChannelTotals F where
  count := s.count + 1
  totals := s.totals.alter i.msg fun t => some (t.getD 0 + i.signedMult)

/-- Every supported message has net weight zero. -/
def balanced (s : ChannelTotals F) : Bool :=
  s.totals.all fun _ v => v == 0

private theorem lookup_fold (xs : List (Interaction F)) (s : ChannelTotals F) (key : Array F) :
    ((xs.foldl add s).totals[key]?).getD 0 = (s.totals[key]?).getD 0 + balanceOf xs key := by
  induction xs generalizing s with
  | nil => simp [balanceOf]
  | cons i xs ih =>
    rw [List.foldl_cons, ih, balanceOf_cons]
    by_cases h : i.msg = key <;> simp [add, Std.HashMap.getElem?_alter, h, add_assoc]

/-- Indexing preserves the field sum at every key, including keys outside the ledger. -/
theorem balanced_fold_iff (xs : List (Interaction F)) :
    (xs.foldl add {}).balanced = true ↔ LogUpBalanced xs := by
  let totals := (xs.foldl add {}).totals
  have lookup (k : Array F) : totals[k]?.getD 0 = balanceOf xs k := by
    simpa [totals] using lookup_fold xs {} k
  change (totals.all fun _ v => v == 0) = true ↔ _
  rw [← Std.HashMap.all_toList, List.all_eq_true]
  constructor
  · intro h k
    rw [← lookup]
    cases hit : totals[k]? with
    | none => rfl
    | some v => exact eq_of_beq (h (k, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit))
  · rintro h ⟨k,v⟩ member
    have val := lookup k
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member, h k] at val
    exact beq_iff_eq.mpr val

private theorem count_fold (xs : List (Interaction F)) (s : ChannelTotals F) :
    (xs.foldl add s).count = s.count + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih => simp [ih, add, Nat.add_assoc, Nat.add_comm 1]

/-- Group the ledger in one pass. Registration uniquely identifies channels by name. -/
abbrev Index (F : Type) [FiniteField F] := Std.HashMap String (ChannelTotals F)

/-- Add an interaction to its named bucket, creating a bucket on first use. -/
def record (acc : Index F) (i : Interaction F) : Index F :=
  acc.alter i.channel.name fun s => some ((s.getD {}).add i)

/-- Build a reusable index for every channel, including verifier interactions. -/
def index (xs : List (Interaction F)) : Index F := xs.foldl record ∅

private theorem get_fold (xs : List (Interaction F)) (acc : Index F) (name : String) :
    ((xs.foldl record acc)[name]?).getD {} =
      (xs.filter fun i => i.channel.name == name).foldl add (acc[name]?.getD {}) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : i.channel.name = name <;> simp [record, Std.HashMap.getElem?_alter, h]

/-- The indexed check enforces the original strict field bound and exact message balance. -/
theorem check_index_iff (xs : List (Interaction F)) (name : String) (bound : ℕ) :
    let s := (index xs)[name]?.getD {}
    (decide (s.count < bound) && s.balanced) = true ↔
      let rows := xs.filter fun i => i.channel.name == name
      rows.length < bound ∧ LogUpBalanced rows := by
  simp [index, get_fold, count_fold, balanced_fold_iff]

end ChannelTotals
end Clean.Air.Flat
