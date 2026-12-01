import SP1Clean.Export.BoundaryPayloadInstallation
import SP1Clean.Export.HintOccupancyProjection
import ToClean.Air.AppendedBuild

/-! # Projecting the signed payload verifier onto the same native execution

All thirteen publisher relabelings retain their original constraints and source
arrays. Erasing the five payload receivers preserves every original signed ledger,
the header, and the execution facts that the queue-peak verifier authenticates.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics BoundaryPayload
private abbrev F := ZMod SP1Prime
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HintPeaks.assembly publisher

/-- All six new ledgers are absent from the original verifier. -/
theorem old_separate (ch : RawChannel F) (old : ch ∈ (prior ctx).channels) : ch ∉ channels := by
  intro added
  have known := List.mem_map_of_mem (f := RawChannel.name) added
  have present := List.mem_map_of_mem (f := RawChannel.name) old
  exact (channels_fresh ctx ch.name known) present

/-- All original tables have the same widths, constraints and original signed ledgers. -/
theorem preserved : Ensemble.SameRows (fun ch => ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw)
    (prior ctx) (marked ctx) := by
  apply Ensemble.SameRows.ofDecoration _ (prior ctx) (marked ctx) (List.length_mapIdx ..) rfl
  intro i
  change Component.SameRows _ (prior ctx).tables[i.val] ((prior ctx).tables.mapIdx (decorate ctx))[i.val]
  rw [List.getElem_mapIdx]
  unfold decorate
  cases found : atPosition i.val with
  | none => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | some f =>
    have eq := original_at ctx f
    rw [position_of_atPosition found,List.getElem?_eq_getElem i.isLt] at eq
    rw [Option.some.inj eq]
    exact (sameRows ctx f).symm

/-- The new witness extends the marked prefix in the same physical order. -/
theorem appended : Ensemble.AppendedTables (marked ctx) (assembly ctx) (extra ctx) := ⟨rfl,rfl⟩

/-- Delete exactly the new rows and the new publication occurrences. -/
def project (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (prior ctx) :=
  (preserved ctx).transport ((appended ctx).project w)

theorem project_header (w : EnsembleWitness (assembly ctx)) : (project ctx w).publicInput = w.publicInput :=
  ((preserved ctx).publicInput _).trans ((appended ctx).publicInput w)

/-- Projection preserves the actual raw ledger, including all zero-gated positions. -/
theorem project_ledger (w : EnsembleWitness (assembly ctx)) (ch : RawChannel F) (old : ch ∈ (prior ctx).channels) :
    (project ctx w).interactionsWith ch = w.interactionsWith ch := by
  have fresh := old_separate ctx ch old
  have absent : ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw := by
    exact ⟨fun eq => fresh (eq ▸ List.mem_cons_self),fun eq => fresh (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rw [project,(preserved ctx).ledger _ ch absent]
  exact ((appended ctx).ledger_of_silent w ch (fun t m used => fresh (extra_registered ctx m used))).symm

/-- The complete raw 125-table witness underlies every accepting 130-table witness. -/
theorem project_valid (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (project ctx w).Constraints ∧ (project ctx w).InteractionsFit .logUp ∧ (project ctx w).Balanced .logUp := by
  refine ⟨(preserved ctx).constraints _ ((appended ctx).constraints w ((preserved ctx).lookupFree (HintPeaks.lookupFree ctx)) checked),?_,?_⟩
  · intro ch old
    rw [project_ledger ctx w ch old]
    exact fit ch (List.mem_append_right _ old)
  · intro ch old
    rw [project_ledger ctx w ch old]
    exact raw ch (List.mem_append_right _ old)

end SP1Clean.Export.NativeShard.SpatialReads.Payload
