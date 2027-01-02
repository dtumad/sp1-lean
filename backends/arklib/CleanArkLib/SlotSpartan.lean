/-
Authors: Devon Tuma
-/
module

public import CleanArkLib.AssertionSpartan
public import CleanArkLib.CommittedSlots

/-! # A Spartan language for physical Clean ensembles

The verifier fixes the ensemble and table capacities, then publishes only its typed header.
Every slot activity bit, row and channel witness belongs to the private assignment.
-/
@[expose] public section

open Clean

namespace CleanArkLib
open Air.Flat Air.Flat.SlotEnsemble

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]
variable (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)

private theorem headerFits : ProvableType.size P ≤ ProvableType.size (fields (width ens caps)) := by
  change ProvableType.size P ≤ width ens caps
  simp [width]

private theorem opensHeader_iff (pub : P F) (cells : Vector F (width ens caps)) :
    CommittedSlots.OpensHeader ens caps pub cells ↔
      assertionPrefix (I := fields (width ens caps)) cells (headerFits ens caps) =
        (fun i : Fin (ProvableType.size P) => (ProvableType.toElements pub)[i.val]) := by
  unfold CommittedSlots.OpensHeader
  rw [ProvableType.ext_iff, funext_iff]
  have atI (i : Fin (ProvableType.size P)) :
      (ProvableType.toElements (header P (.fromArray cells.toArray (.empty F))))[i.val] =
      assertionPrefix (I := fields (width ens caps)) cells (headerFits ens caps) i := by
    simp only [header, ProvableType.Clean.eval_varFromOffset, ProvableType.toElements_fromElements,
      assertionPrefix, ProvableType.toElements_fields]
    have inCells : i.val < width ens caps := i.isLt.trans_le (headerFits ens caps)
    change (Vector.mapRange (ProvableType.size P) (fun j => cells.toArray[0 + j]?.getD 0))[i.val] = cells[i.val]'inCells
    rw [Vector.getElem_mapRange]
    have bound : i.val < cells.toArray.size := by rw [Vector.size_toArray]; exact i.isLt.trans_le (headerFits ens caps)
    simp [Array.getElem?_eq_getElem bound]
  constructor
  · intro h i
    exact (atI i).symm.trans (h i.val i.isLt)
  · intro h i hi
    exact (atI ⟨i,hi⟩).trans (h ⟨i,hi⟩)

variable [ComputableRingChar F]

/-- Spartan accepts the public header as a true statement exactly when some private
physical assignment meets the native slot verifier, including every local row and channel.
Both setup steps depend only on the ensemble and public capacities. -/
theorem slot_spartan_language_iff {c : FormalAssertion F (fields (width ens caps))}
    (built : circuit? ens caps = some c) (system : AssertionR1CS c) (pub : P F) :
    let x := ProvableType.size P
    let w := system.signals - (x + 1)
    let statement := spartanStatement system.rows (fun i : Fin x => (ProvableType.toElements pub)[i.val]) w
    (∃ cells, CommittedSlots.Valid ens caps pub cells) ↔
      ∃ padded, (statement, padded) ∈
        Spartan.r1csRelation F (Spartan.PublicParams.forSize (size system.rows.length x w)) := by
  intro x w statement
  have source := system.spartan_language_iff (headerFits ens caps)
    (fun i : Fin x => (ProvableType.toElements pub)[i.val]) (fun cells _ => circuit?_assumptions built cells)
  refine Iff.trans (exists_congr fun cells => ?_) source
  exact and_congr (opensHeader_iff ens caps pub cells) (circuit?_accepts_iff built cells).symm

end CleanArkLib
