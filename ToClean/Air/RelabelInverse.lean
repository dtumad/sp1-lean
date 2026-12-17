module

public import ToClean.Air.EnsembleRelabel

/-! # Inverses of same-row relabelings on complete physical witnesses

Reattaching the original component per slot recovers the original arrays, shared
prover data and public input. This lets both the source reader and the decorated
verifier use exactly the same original witness.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.Ensemble.SameRows
variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P] {a b : Ensemble F P}

private theorem ext_rows {x y : EnsembleWitness a} (tables : x.tables = y.tables) (pub : x.publicInput = y.publicInput) : x = y := by
  cases x
  cases y
  cases tables
  cases pub
  rfl

/-- Applying the inverse relabeling recovers the very same witness, including its complete table data. -/
theorem transport_symm {keep : RawChannel F → Prop} (same : Ensemble.SameRows keep a b) (w : EnsembleWitness a) :
    same.transport (same.symm.transport w) = w := by
  let back := same.transport (same.symm.transport w)
  apply ext_rows (x := back) (y := w) _ ((same.publicInput _).trans (same.symm.publicInput w))
  apply List.ext_getElem
  · exact back.same_length.symm.trans w.same_length
  · intro n inside right
    have pos : n < a.tables.length := back.same_length.symm ▸ inside
    apply Table.ext_iff.mpr
    refine ⟨(back.same_circuits _ pos).symm.trans (w.same_circuits _ pos),?_,?_⟩
    · exact (same.rows _ ⟨n,pos⟩).trans (same.symm.rows w ⟨n,same.length ▸ pos⟩)
    · exact (back.same_data _ (List.getElem_mem inside)).trans ((same.data _).trans ((same.symm.data w).trans (w.same_data _ (List.getElem_mem right)).symm))

end Clean.Air.Flat.Ensemble.SameRows
