module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadTape
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.List.Sort

/-! # Grouping the original payload receipts by retirement

The compiler stably sorts the physical occurrences by their decoded clock, then
splits adjacent equal clocks in one pass. Each nonempty group accounts for all
of its removals and additions before updating the complete boundary size.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- A physical payload occurrence carried by the native compiler. -/
abbrev Receipt := Contribution SP1Field

/-- Incoming retirement clock carried by the actual native contribution. -/
@[expose] def Contribution.time (c : Receipt) : ℕ := Address.toNat c.source.clock

/-- Clock of a group. Every group emitted by the compiler has a first receipt. -/
def groupClock : List Receipt → ℕ
  | [] => 0
  | c :: _ => c.time

/-- Partition by retirement clock, retaining repeated and zero-change receipts. -/
def clockGroups (receipts : List Receipt) : List (List Receipt) :=
  (receipts.mergeSort (fun a b => decide (a.time ≤ b.time))).splitBy (fun a b => a.time == b.time)

/-- The partition covers exactly the original multiset of physical occurrences. -/
theorem clockGroups_perm (receipts : List Receipt) : (clockGroups receipts).flatten.Perm receipts := by
  rw [clockGroups,List.flatten_splitBy]
  exact List.mergeSort_perm _ _

/-- Every emitted group is nonempty and contains receipts of just one clock. -/
theorem clockGroups_members {receipts : List Receipt} {bucket : List Receipt} (inside : bucket ∈ clockGroups receipts) :
    bucket ≠ [] ∧ ∀ c ∈ bucket, c.time = groupClock bucket := by
  have nonempty := List.ne_nil_of_mem_splitBy inside
  have equal := List.isChain_of_mem_splitBy inside
  have : Trans (fun a b : Receipt => a.time = b.time) (fun a b : Receipt => a.time = b.time)
      (fun a b : Receipt => a.time = b.time) := ⟨Eq.trans⟩
  have chain : bucket.IsChain (fun a b => a.time = b.time) := by simpa only [beq_iff_eq] using equal
  have pair := List.isChain_iff_pairwise.mp chain
  refine ⟨nonempty,?_⟩
  cases bucket with
  | nil => contradiction
  | cons head tail =>
    intro c belongs
    rcases List.mem_cons.mp belongs with rfl | rest
    · rfl
    · exact (List.pairwise_cons.mp pair |>.1 c rest).symm

private theorem strict_clocks (buckets : List (List Receipt))
    (each : ∀ b ∈ buckets, ∀ c ∈ b, c.time = groupClock b)
    (ordered : buckets.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x.time ≤ y.time))
    (distinct : buckets.IsChain (fun a b => ∃ ha hb, ((a.getLast ha).time == (b.head hb).time) = false)) :
    buckets.IsChain (fun a b => groupClock a < groupClock b) := by
  match buckets with
  | [] | [_] => simp
  | a :: b :: rest =>
    obtain ⟨ha,hb,different⟩ := (List.isChain_cons_cons.mp distinct).1
    have last := List.getLast_mem (l := a) ha
    have first := List.head_mem (l := b) hb
    have le := (List.pairwise_cons.mp ordered).1 b List.mem_cons_self _ last _ first
    rw [each a List.mem_cons_self _ last,each b (List.mem_cons_of_mem _ List.mem_cons_self) _ first] at different le
    exact List.isChain_cons_cons.mpr ⟨lt_of_le_of_ne le (by simpa using different),
      strict_clocks _ (fun l h => each l (List.mem_cons_of_mem _ h)) (List.pairwise_cons.mp ordered).2
        (List.isChain_cons_cons.mp distinct).2⟩

/-- Distinct emitted groups advance strictly in the native retirement order. -/
theorem clockGroups_order (receipts : List Receipt) :
    (clockGroups receipts).Pairwise (fun a b => groupClock a < groupClock b) := by
  let le (a b : Receipt) := decide (a.time ≤ b.time)
  have sorted := List.pairwise_mergeSort (le := le)
    (fun a b c => by simp only [le,decide_eq_true_eq]; exact Nat.le_trans)
    (fun a b => by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total _ _) receipts
  have flattened : (clockGroups receipts).flatten.Pairwise (fun a b => a.time ≤ b.time) := by
    rw [clockGroups,List.flatten_splitBy]
    exact sorted.imp fun h => of_decide_eq_true h
  have : Trans (fun a b => groupClock a < groupClock b) (fun a b => groupClock a < groupClock b)
      (fun a b => groupClock a < groupClock b) := ⟨Nat.lt_trans⟩
  exact List.isChain_iff_pairwise.mp (strict_clocks _ (fun _ h => (clockGroups_members h).2)
    (List.pairwise_flatten.mp flattened).2 (List.isChain_getLast_head_splitBy (fun a b : Receipt => a.time == b.time) (receipts.mergeSort le)))

/-- Fill whole-cut payloads with a single chronological prefix scan. -/
@[expose] def compileGroups (initial : ℕ) : List (List Receipt) → List RetirementGroup
  | [] => []
  | bucket :: rest =>
    let consumed := (bucket.map (fun c => Address.toNat c.consumed)).sum
    let produced := (bucket.map (fun c => Address.toNat c.produced)).sum
    let after := initial + produced - consumed
    ⟨groupClock bucket,bucket,initial,after⟩ :: compileGroups after rest

/-- Each scanned group carries exactly the source occurrences at that clock. -/
theorem compileGroups_receipts (initial : ℕ) (buckets : List (List Receipt)) :
    (compileGroups initial buckets).map RetirementGroup.receipts = buckets := by
  induction buckets generalizing initial with
  | nil => rfl
  | cons b bs ih => simp only [compileGroups,List.map_cons,ih]

end SP1Clean.BoundaryPayload
