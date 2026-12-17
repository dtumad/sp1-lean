module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadTape

/-! # Funding all grouping messages across the ordered retirement tape

Every original occurrence reappears on exactly one live part. The private prefix
chains begin exactly once for each nonempty retirement and each terminal summary
is paid by that group's last occurrence.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

private theorem opening (g : RetirementGroup) (rank : ℕ) : (g.retirement rank).start = Prefix.encode (Address.ofNat g.clock) 0 0 0 := by
  have z : Address.ofNat (p := SP1Prime) 0 = 0 := by decide
  simp only [RetirementGroup.retirement,Retirement.encode,Retirement.start,Prefix.encode,z]

private theorem closing (g : RetirementGroup) (rank : ℕ) : assembled (Address.ofNat g.clock) 0 0 0 g.receipts = (g.retirement rank).summary := by
  simp only [RetirementGroup.retirement,Retirement.encode_summary,assembled,Nat.zero_add,RetirementGroup.consumed,RetirementGroup.produced]

private theorem single (g : RetirementGroup) (rank limit : ℕ) (good : g.Valid limit) :
    ((g.retirement rank).start :: (g.parts.filter (fun p => p.more = 1)).map Part.next) = g.parts.map Part.before ∧
    (g.parts.filter (fun p => p.last = 1)).map Part.next = [(g.retirement rank).summary] := by
  have each := compileParts_ledgers (Address.ofNat g.clock) 0 0 0 g.receipts good.nonempty good.sameClock
  rw [← opening g rank,closing g rank] at each
  exact each

/-- Original source occurrence multiplicity and order are preserved across all group boundaries. -/
theorem tape_receipts (groups : List RetirementGroup) : (groups.flatMap RetirementGroup.parts).map Part.receipt =
    groups.flatMap RetirementGroup.receipts := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,List.map_append,RetirementGroup.parts,compileParts_receipts,ih]

/-- Every constructed part is live even when it processes a zero-change receipt. -/
theorem compileParts_active (n spent made : ℕ) (cs : List (Contribution SP1Field)) : ∀ p ∈ compileParts n spent made cs, p.active = 1 := by
  induction cs generalizing n spent made with
  | nil => simp [compileParts]
  | cons c cs ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Part.encode_active ..
    · exact ih _ _ _ p tail

/-- The exact terminal retirement startups and summaries of the complete tape match all parts. -/
theorem tape_prefix_ledgers (groups : List RetirementGroup) (limit rank initial final : ℕ) (valid : TapeValid limit rank initial final groups) :
    let ps := groups.flatMap RetirementGroup.parts
    let rs := compileRetirements rank groups
    ((rs.map Retirement.start ++ (ps.filter (fun p => p.more = 1)).map Part.next).Perm (ps.map Part.before)) ∧
    ((ps.filter (fun p => p.last = 1)).map Part.next = rs.map Retirement.summary) := by
  induction groups generalizing rank initial with
  | nil => exact ⟨.nil,rfl⟩
  | cons g gs ih =>
    obtain ⟨good,_,_,tailValid⟩ := valid
    obtain ⟨prefixes,summaries⟩ := ih _ _ tailValid
    obtain ⟨first,last⟩ := single g rank limit good
    dsimp only
    simp only [List.flatMap_cons,compileRetirements,List.map_cons,List.filter_append,List.map_append,List.cons_append]
    constructor
    · rw [← first]
      apply List.Perm.cons
      rw [← List.append_assoc]
      exact ((List.perm_append_comm.append_right _).trans (by rw [List.append_assoc]; exact prefixes.append_left _))
    · rw [last,summaries,List.singleton_append]

end SP1Clean.BoundaryPayload
