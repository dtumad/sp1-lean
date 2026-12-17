module

public import ToClean.Air.EnsembleBuild

/-! # Canonical ensemble witnesses are determined by their public input and physical arrays

Clean's indexed ensemble witness stores verifier-owned component identities and derives the
common prover data from the committed rows. This extensionality lemma belongs next to the
upstream witness constructor.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.EnsembleWitness
variable {F : Type} [FiniteField F] {Public : TypeMap} [ProvableType Public] {ens : Ensemble F Public}

/-- Equal public headers and physical row arrays identify canonical witnesses for the same ensemble. -/
theorem eq_of_cells {w v : EnsembleWitness ens} (header : w.publicInput = v.publicInput)
    (cells : w.tables.map Table.table = v.tables.map Table.table) : w = v := by
  have layout := w.tables_map_component.trans v.tables_map_component.symm
  have pairs : w.tables.map (fun t => (t.component,t.table)) = v.tables.map (fun t => (t.component,t.table)) := by
    rw [← List.zip_map',← List.zip_map',layout,cells]
  have canonical : w.data = v.data := by
    simp only [EnsembleWitness.data,deriveProverData,header,deriveTables_congr pairs]
  have len := w.same_length.symm.trans v.same_length
  have same : w.tables = v.tables := by
    apply List.ext_getElem len
    intro i a b
    have row := congrArg (fun ts => ts[i]?) cells
    have comp := congrArg (fun ts => ts[i]?) layout
    simp only [List.getElem?_map,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.map_some] at row comp
    exact Table.ext_iff.mpr ⟨Option.some.inj comp,Option.some.inj row,
      (w.same_data _ (List.getElem_mem a)).trans (canonical.trans (v.same_data _ (List.getElem_mem b)).symm)⟩
  cases w
  cases v
  cases same
  cases header
  rfl

end Clean.Air.Flat.EnsembleWitness
