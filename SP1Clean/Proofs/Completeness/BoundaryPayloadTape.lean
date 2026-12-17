module

public import SP1Clean.Proofs.Completeness.BoundaryPayloadGroups
public import SP1Clean.Soundness.BoundaryPayloadChronology

/-! # Constructing the sparse retirement chronology

Starting at rank zero, each contributing retirement advances the rank to its
clock plus one. The two full boundary payloads agree when the list is empty.
-/

public section

open Clean

namespace SP1Clean.BoundaryPayload
open Circuit

/-- A valid ordered group tape begins at a complete cut and ends at the public final amount. -/
@[expose] def TapeValid (limit rank initial final : ℕ) : List RetirementGroup → Prop
  | [] => initial = final
  | g::gs => g.Valid limit ∧ rank ≤ g.clock ∧ initial = g.before ∧ TapeValid limit (g.clock+1) g.after final gs

/-- Physical retirement rows, retaining the sparse predecessor rank across gaps. -/
@[expose] def compileRetirements (rank : ℕ) : List RetirementGroup → List (Retirement SP1Field)
  | [] => []
  | g::gs => g.retirement rank :: compileRetirements (g.clock+1) gs

/-- Private endpoint rank, including rank zero for an empty tape at shard entry. -/
@[expose] def finalRank (rank : ℕ) : List RetirementGroup → ℕ
  | [] => rank
  | g::gs => finalRank (g.clock+1) gs

/-- Only the actual nonempty groups contribute a physical retirement row. -/
theorem compileRetirements_length (rank : ℕ) (groups : List RetirementGroup) :
    (compileRetirements rank groups).length = groups.length := by
  induction groups generalizing rank <;> simp [compileRetirements, *]

/-- Every live retirement satisfies the full signed transition and the semantic cut limit. -/
theorem compileRetirements_valid (limit rank initial final : ℕ) (groups : List RetirementGroup)
    (valid : TapeValid limit rank initial final groups) : ∀ r ∈ compileRetirements rank groups, r.Valid limit ∧ r.active = 1 := by
  induction groups generalizing rank initial with
  | nil => simp [compileRetirements]
  | cons g gs ih =>
    obtain ⟨good,ordered,_,rest⟩ := valid
    intro r member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨g.retirement_valid good rank ordered,rfl⟩
    · exact ih _ _ rest _ tail

/-- The transition endpoints fund the next sparse group, or directly fund the terminal endpoint. -/
theorem compileRetirements_edges (limit rank initial final : ℕ) (groups : List RetirementGroup)
    (valid : TapeValid limit rank initial final groups) :
    let rows := compileRetirements rank groups
    let first : Cut SP1Field := (Address.ofNat rank,Address.ofNat initial)
    let last : Cut SP1Field := (Address.ofNat (finalRank rank groups),Address.ofNat final)
    (first :: rows.map (fun r => r.edge.2)).Perm (last :: rows.map (fun r => r.edge.1)) := by
  induction groups generalizing rank initial with
  | nil =>
    obtain rfl := valid
    exact .refl _
  | cons g gs ih =>
    obtain ⟨_,_,rfl,next⟩ := valid
    have tail := ih _ _ next
    let opening : Cut SP1Field := (Address.ofNat rank,Address.ofNat g.before)
    let closing : Cut SP1Field := (Address.ofNat (g.clock+1),Address.ofNat g.after)
    let last : Cut SP1Field := (Address.ofNat (finalRank (g.clock+1) gs),Address.ofNat final)
    let rows := compileRetirements (g.clock+1) gs
    change (opening :: closing :: rows.map (fun r => r.edge.2)).Perm (last :: opening :: rows.map (fun r => r.edge.1))
    exact (tail.cons opening).trans (.swap _ _ _)

end SP1Clean.BoundaryPayload
