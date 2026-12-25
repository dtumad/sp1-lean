module

public import SP1Clean.Export.BoundaryPayloadProjection
import ToClean.Air.AppendedAuthentication

/-! # The four private payload ledgers on the original verifier witness

The relabeled 125-table prefix contributes only to the two source channels. All
physical sites on the other four new channels come from the five appended tables.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HintPeaks.assembly marked assembly

/-- Each private ledger consists exactly of the appended physical sites, including padding. -/
theorem internal_ledger (w : EnsembleWitness (assembly ctx)) (ch : RawChannel SP1Field)
    (member : ch ∈ channels) (internal : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw) :
    w.interactionsWith ch = (w.tables.drop (marked ctx).tables.length).flatMap (·.interactionsWith ch) := by
  have absent : ch ∉ (prior ctx).channels := fun old => old_separate ctx ch old member
  have quiet := (project ctx w).interactionsWith_nil_of_not_registered ch absent
  change ((preserved ctx).transport ((appended ctx).project w)).interactionsWith ch = [] at quiet
  rw [(preserved ctx).ledger _ ch internal] at quiet
  rw [(appended ctx).ledger,quiet,List.nil_append]

/-- Read the five actual tables and their component assignments without imposing a fixed
height on any of the four dynamic tables. -/
theorem suffix_tables (w : EnsembleWitness (assembly ctx)) :
    ∃ r h p s e : Table SP1Field, w.tables.drop (marked ctx).tables.length = [r,h,p,s,e] ∧
      r.component = ramComponent ∧ h.component = hostComponent ∧ p.component = partComponent ∧
      s.component = retirementComponent ctx.limits.boundaryBytes ∧
      e.component = endpointsComponent ctx.limits.boundaryBytes (ctx.source.resources .boundaryBytes)
        (ctx.target.resources .boundaryBytes) := by
  have parts := (appended ctx).suffix_components w
  generalize tablesEq : w.tables.drop (marked ctx).tables.length = ts at parts
  change ts.map Table.component = [_,_,_,_,_] at parts
  obtain ⟨r,ts,hr,rs,rest⟩ := List.map_eq_cons_iff.mp parts
  obtain ⟨h,ts,hh,hs,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨p,ts,hp,ps,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨s,ts,hs',ss,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨e,ts,he,es,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain rfl := List.map_eq_nil_iff.mp rest
  exact ⟨r,h,p,s,e,by simp only [hr,hh,hp,hs',he],rs,hs,ps,ss,es⟩

end SP1Clean.Export.NativeShard.SpatialReads.Payload
