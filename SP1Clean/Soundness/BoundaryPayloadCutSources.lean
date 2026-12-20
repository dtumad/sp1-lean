module

public import SP1Clean.Soundness.BoundaryPayloadChronology

/-! # Every bounded cut is funded by the original signed receipts

A signed sum collapses all intermediate prefixes before a chosen clock. Every
receipt occurrence contributes its original change exactly once, including when
its old and new populations agree. This gives a direct inequality on the source
list at every cut of an accepting history.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit Multiset.RankedGrounding

/-- Observe the signed byte total of a prefix only when its retirement has occurred. -/
@[expose] def Prefix.beforeCut (cut : ℕ) (r : Prefix SP1Field) : ℤ :=
  if Address.toNat r.clock < cut then (Address.toNat r.produced : ℤ) - Address.toNat r.consumed else 0

/-- Signed work of the complete original RAM or host contribution. -/
@[expose] def Contribution.beforeCut (cut : ℕ) (c : Contribution SP1Field) : ℤ :=
  if Address.toNat c.source.clock < cut then (Address.toNat c.produced : ℤ) - Address.toNat c.consumed else 0

private theorem part_before (cut : ℕ) (r : Part SP1Field) (valid : r.Valid) :
    r.next.beforeCut cut = r.before.beforeCut cut + r.receipt.beforeCut cut := by
  obtain ⟨_,_,_,clock,_,spent,made⟩ := valid
  have spent := spent.2.2.2
  have made := made.2.2.2
  change Address.toNat r.nextConsumed = Address.toNat r.before.consumed + Address.toNat r.receipt.consumed at spent
  change Address.toNat r.nextProduced = Address.toNat r.before.produced + Address.toNat r.receipt.produced at made
  simp only [Part.next,Prefix.beforeCut,Contribution.beforeCut,clock]
  split_ifs <;> omega

private theorem sum_changes {α : Type*} (xs : List α) (before receipt next : α → ℤ)
    (valid : ∀ x ∈ xs, next x = before x + receipt x) :
    (xs.map next).sum = (xs.map before).sum + (xs.map receipt).sum := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have one := valid x (List.mem_cons_self ..)
    have rest := ih (fun x m => valid x (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Exact cancellation of every internal prefix, irrespective of the order of the physical tables. -/
theorem grouped_before (cut : ℕ) (parts : List (Part SP1Field)) (rows : List (Retirement SP1Field))
    (valid : ∀ r ∈ parts, r.Valid)
    (grouped : (rows.map Retirement.start ++ parts.map Part.next).Perm
      (rows.map Retirement.summary ++ parts.map Part.before)) :
    (rows.map (Retirement.beforeCut cut)).sum = (parts.map (fun r => r.receipt.beforeCut cut)).sum := by
  have closed := (grouped.map (Prefix.beforeCut cut)).sum_eq
  have empty (r : Retirement SP1Field) : r.start.beforeCut cut = 0 := by
    simp only [Retirement.start, Prefix.beforeCut, sub_self, ite_self]
  have opening (rs : List (Retirement SP1Field)) : (rs.map (fun r => r.start.beforeCut cut)).sum = 0 := by
    induction rs with
    | nil => rfl
    | cons r rest ih => rw [List.map_cons,List.sum_cons,empty,ih,zero_add]
  change ((rows.map Retirement.start ++ parts.map Part.next).map _).sum =
    ((rows.map Retirement.summary ++ parts.map Part.before).map _).sum at closed
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,opening,zero_add] at closed
  change _ = (rows.map (Retirement.beforeCut cut)).sum + _ at closed
  have accounted := sum_changes parts (fun r => r.before.beforeCut cut) (fun r => r.receipt.beforeCut cut)
    (fun r => r.next.beforeCut cut) (fun r m => part_before cut r (valid r m))
  omega

/-- The public starting total plus all original signed transfers before the chosen clock
is within the verifier limit. Each permutation has the orientation of its actual unit channel. -/
theorem sources_before_cut (cut limit : ℕ) (sources : List (Contribution SP1Field))
    (parts : List (Part SP1Field)) (rows : List (Retirement SP1Field)) (start finish : Cut SP1Field)
    (partsChecked : ∀ r ∈ parts, r.Valid) (stepsChecked : ∀ r ∈ rows, r.Valid limit ∧ r.active = 1)
    (source : sources.Perm (parts.map Part.receipt))
    (grouped : (rows.map Retirement.start ++ parts.map Part.next).Perm
      (rows.map Retirement.summary ++ parts.map Part.before))
    (balanced : EndpointBalanced (↑rows) Retirement.edge start finish) (initial : Address.toNat start.2 ≤ limit) :
    (Address.toNat start.2 : ℤ) + (sources.map (Contribution.beforeCut cut)).sum ≤ limit := by
  rw [(source.map (Contribution.beforeCut cut)).sum_eq,List.map_map]
  change _ + (parts.map (fun r => r.receipt.beforeCut cut)).sum ≤ _
  rw [← grouped_before cut parts rows partsChecked grouped]
  exact payload_before_cut cut limit rows start finish stepsChecked balanced initial

private theorem split_parts (rs : List (Part SP1Field)) (bits : ∀ r ∈ rs, r.Valid ∧ r.active = 1) :
    ((rs.filter (fun r => r.more = 1)) ++ (rs.filter (fun r => r.last = 1))).Perm rs := by
  induction rs with
  | nil => exact List.Perm.nil
  | cons r rest ih =>
    have tail := ih (fun t m => bits t (List.mem_cons_of_mem _ m))
    obtain ⟨⟨more,last,_,_,_,_,_⟩,live⟩ := bits r (List.mem_cons_self ..)
    change r.more + r.last = 1 at live
    rcases more with zero | one
    · have hlast : r.last = 1 := by simpa only [zero,zero_add] using live
      simp only [List.filter_cons,zero,hlast,zero_ne_one,decide_false,decide_true,Bool.false_eq_true,
        ite_false,ite_true]
      exact List.perm_middle.trans (tail.cons r)
    · have hlast : r.last = 0 := by simpa only [one,add_eq_left] using live
      simpa only [List.filter_cons,one,hlast,zero_ne_one,decide_false,decide_true,Bool.false_eq_true,
        ite_false,ite_true,List.cons_append] using tail.cons r

/-- The two separate native ledgers give the permutation containing every original prefix,
including every zero-change transition. -/
theorem combine_prefix_ledgers (rows : List (Retirement SP1Field)) (parts : List (Part SP1Field))
    (bits : ∀ r ∈ parts, r.Valid ∧ r.active = 1)
    (prefixes : (rows.map Retirement.start ++ (parts.filter (fun r => r.more = 1)).map Part.next).Perm
      (parts.map Part.before))
    (summaries : ((parts.filter (fun r => r.last = 1)).map Part.next).Perm (rows.map Retirement.summary)) :
    (rows.map Retirement.start ++ parts.map Part.next).Perm (rows.map Retirement.summary ++ parts.map Part.before) := by
  have separated := (split_parts parts bits).map Part.next
  rw [List.map_append] at separated
  have join := prefixes.append summaries
  rw [List.append_assoc] at join
  exact ((List.Perm.refl _).append separated.symm).trans (join.trans List.perm_append_comm)

end SP1Clean.BoundaryPayload
