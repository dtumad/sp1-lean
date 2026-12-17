module

public import ToClean.Air.StrengthenedSlot
public import ToClean.Air.EnsembleRelabel

/-! # Composing physical table extensions

Clean's flat ensemble checks a complete registry. This addition tracks a contiguous
block of that registry through several extensions. A replacement may widen rows and
introduce new channels. Its projection must preserve every occurrence on retained
channels, including repetitions and zero multiplicities, at the newly derived data.
A projection says nothing about traffic outside the block or the verifier itself.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat

open Circuit

variable {F : Type} [FiniteField F] {keep keep' : RawChannel F → Prop}

namespace Component

variable {a b c : Component F}

/-- A decoration with no lookups survives a change of the canonical data environment. -/
theorem SameRows.strengthening (same : SameRows keep a b)
    (free : a.operations.lookups = []) : a.Strengthening b keep where
  width := same.width.le
  fixed := same.fixed
  constraints row _ _ size valid := by
    rw [same.width, ← size, Array.extract_size]
    apply a.constraintsHold_setData free
    simpa only [Operations.ConstraintsHold, same.constraints, same.lookups] using valid
  interactions ch kept row _ _ size := by
    rw [same.width, ← size, Array.extract_size]
    simp only [Operations.interactionValuesWith, same.interactions ch kept]
    exact List.map_congr_left fun _ _ => AbstractInteraction.eval_congr rfl

/-- Passing through an intermediate width keeps the very same prefix of the final row. -/
theorem Strengthening.trans (ab : a.Strengthening b keep) (bc : b.Strengthening c keep') :
    a.Strengthening c (fun ch => keep ch ∧ keep' ch) where
  width := le_trans ab.width bc.width
  fixed := ab.fixed.trans bc.fixed
  constraints row data data' size valid := by
    have length : (row.extract 0 b.width).size = b.width := by
      simp only [Array.size_extract, size, Nat.min_eq_left bc.width, Nat.sub_zero]
    have h := ab.constraints _ data data' length (bc.constraints row data data size valid)
    simpa only [Array.extract_extract, Nat.zero_add, Nat.min_eq_left ab.width] using h
  interactions ch kept row data data' size := by
    have length : (row.extract 0 b.width).size = b.width := by
      simp only [Array.size_extract, size, Nat.min_eq_left bc.width, Nat.sub_zero]
    have h := (ab.interactions ch kept.1 _ data data' length).trans
      (bc.interactions ch kept.2 row data data size)
    simpa only [Array.extract_extract, Nat.zero_add, Nat.min_eq_left ab.width] using h

end Component

/-- A block starting at `offset` whose physical rows project back to the base inventory. -/
structure TableExtension (keep : RawChannel F → Prop) (base whole : List (Component F))
    (offset : ℕ := 0) : Prop where
  length : base.length + offset ≤ whole.length
  slot : ∀ i : Fin base.length, base[i.val].Strengthening
    (whole[i.val + offset]'(by have := i.isLt; omega)) keep

namespace TableExtension

variable {base middle whole : List (Component F)} {start shift : ℕ}

/-- Install initialization and terminal providers around a lookup-free block. -/
theorem frame (front back : List (Component F)) (free : LookupFree base) :
    TableExtension (fun _ => True) base (front ++ (base ++ back)) front.length := by
  refine ⟨by simp only [List.length_append]; omega, ?_⟩
  intro i
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel, List.getElem_append_left i.isLt]
  exact .refl _ (free _ (List.getElem_mem _))

/-- Compose placement and prefix recovery, retaining precisely the common channels. -/
theorem trans (first : TableExtension keep base middle start)
    (second : TableExtension keep' middle whole shift) :
    TableExtension (fun ch => keep ch ∧ keep' ch) base whole (start + shift) := by
  have h := first.length
  have h' := second.length
  refine ⟨by omega, ?_⟩
  intro i
  have tail := second.slot ⟨i.val + start, by omega⟩
  simp only [← Nat.add_assoc]
  exact (first.slot i).trans tail

/-- A wrapper may replace a single registered component before appending providers. -/
theorem replace {before after : Component F} (pos : TableSlot base before)
    (proof : before.Strengthening after keep) (free : LookupFree base) (extra : List (Component F)) :
    TableExtension keep base (base.set pos.index.val after ++ extra) := by
  refine ⟨by simp, ?_⟩
  intro i
  rw [List.getElem_append_left (by simp), List.getElem_set]
  split
  next eq =>
    obtain rfl : pos.index = i := Fin.ext eq
    rwa [pos.component_eq]
  next =>
    have same := Component.Strengthening.refl _ (free _ (List.getElem_mem i.isLt))
    exact ⟨same.width, same.fixed, same.constraints, fun ch _ => same.interactions ch trivial⟩

section
variable {Public : TypeMap} [ProvableType Public] {old new : Ensemble F Public}
    (ext : TableExtension keep old.tables new.tables)

/-- Project a prefix and derive its witness data from the retained cells. -/
def project (w : EnsembleWitness new) : EnsembleWitness old :=
  w.projectPrefix old ext.length (fun i => (ext.slot i).width) (fun i => (ext.slot i).fixed)

theorem constraints (w : EnsembleWitness new) (checked : w.Constraints) :
    (ext.project w).Constraints :=
  w.projectPrefix_constraints_of ext.length (fun i => (ext.slot i).width) (fun i => (ext.slot i).fixed)
    (fun i row => (ext.slot i).constraints row _ _) checked

/-- This equality covers just the retained physical tables. Verifier and suffix
interactions must be accounted for separately. -/
theorem ledger (w : EnsembleWitness new) (ch : RawChannel F) (kept : keep ch) :
    (ext.project w).tables.flatMap (·.interactionsWith ch) =
      (w.tables.take old.tables.length).flatMap (·.interactionsWith ch) :=
  w.projectPrefix_tables_interactions ext.length (fun i => (ext.slot i).width) (fun i => (ext.slot i).fixed)
    ch (fun i row => (ext.slot i).interactions ch kept row _ _)

end
end TableExtension

end Clean.Air.Flat
