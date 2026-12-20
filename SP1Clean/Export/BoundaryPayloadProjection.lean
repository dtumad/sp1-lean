module

public import SP1Clean.Export.BoundaryPayloadInstallation
import SP1Clean.Export.HintOccupancyProjection
import ToClean.Air.AppendedBuild

/-! # Projecting the signed payload verifier onto the same native execution

All thirteen publisher relabelings retain their original constraints and source
arrays. Erasing the five payload receivers preserves every original signed ledger,
the header, and the execution facts that the queue-peak verifier authenticates.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat Semantics BoundaryPayload
variable (ctx : InstalledAssembly.Context)

attribute [local irreducible] HintPeaks.assembly publisher

/-- All six new ledgers are absent from the original verifier. -/
theorem old_separate (ch : RawChannel SP1Field) (old : ch ∈ (prior ctx).channels) : ch ∉ channels := by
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

/-- Every original slot is decorated at its own index before receiver tables are appended. -/
theorem decorated_at {i : ℕ} (inside : i < 125) :
    (assembly ctx).tables[i]? = ((prior ctx).tables[i]?).map (decorate ctx i) := by
  let old := TableSlot.ofIndex (prior ctx).tables ⟨i, by rwa [HintPeaks.table_count]⟩
  exact ((appended ctx).prefixSlot (old.mapIdx (decorate ctx))).lookup.trans
    (congrArg (Option.map (decorate ctx i)) old.lookup.symm)

section
attribute [local irreducible] SpatialReads.assembly WriteSourceRegistry.base WriteSourceRegistry.withSources assembly

/-- Resolve an original slot through resource accounting and the final payload publications. -/
theorem retained_component {i : Nat} (lower : 3 ≤ i) (upper : i < 98)
    (rom : i ≠ 6) (hint : i ≠ 63) (oldComponent : Component SP1Field)
    (registered : (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target
      ctx.rebasedHintQueue).tables[i]? = some oldComponent) :
    (assembly ctx).tables[i]? = some (decorate ctx i oldComponent) := by
  have base := (spatial_component_at ctx ⟨i, upper⟩ lower).trans registered
  rw [decorated_at ctx (by omega), retains ctx (by omega),
    HostResources.retains_spatial ctx (by omega) rom hint (by omega), base, Option.map_some]

/-- The program ROM is the only fixed provider changed by accounting. All other
fixed providers survive both the readback and the payload publication passes. -/
theorem fixed_provider_at (id : WriteMixedFixedResources.Index) (other : id ≠ .program) :
    (assembly ctx).tables[WriteMixedFixedResources.position id]? =
      some (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id) := by
  let i := WriteMixedFixedResources.position id
  have unchanged : 3 ≤ i ∧ i < 98 ∧ i ≠ 6 ∧ i ≠ 63 ∧
      (WriteSourceRegistry.sourceAt i).isNone = true ∧ (atPosition i).isNone = true := by
    dsimp only [i]
    cases id with
    | program => exact (other rfl).elim
    | initial b | permission b | hint b | check b | final b => cases b <;> decide
  obtain ⟨lo, hi, rom, hint, source, payload⟩ := unchanged
  let final := ctx.rebasedHintQueue
  have installed : (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target final).tables[i]? =
      some (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id) := by
    rw [WriteSourceRegistry.tables_eq, List.getElem?_mapIdx]
    have base := WriteMixedFixedResources.registered_at ctx.image ctx.source ctx.target final id
    rw [base, Option.map_some]
    simp only [WriteSourceRegistry.decorate, Option.isNone_iff_eq_none.mp source, Option.elim_none]
  rw [retained_component ctx lo hi rom hint _ installed]
  simp only [decorate, Option.isNone_iff_eq_none.mp payload, Option.elim_none]

end

/-- The extension keeps the original rows and is silent on the retained channels. -/
theorem stage : Machine.StageProjection (prior ctx) (marked ctx) (assembly ctx)
    (fun ch => ch ≠ ramChannel.toRaw ∧ ch ≠ headerChannel.toRaw) (extra ctx) where
  preserved := preserved ctx
  appended := appended ctx
  registered := fun _ h => List.mem_append_right _ h
  retained := by
    intro ch old
    have fresh := old_separate ctx ch old
    exact ⟨fun eq => fresh (eq ▸ List.mem_cons_self), fun eq => fresh (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
  silent := fun ch old _ added used => old_separate ctx ch old (extra_registered ctx added used)

/-- Delete exactly the new rows and the new publication occurrences. -/
@[expose] def project (w : EnsembleWitness (assembly ctx)) : EnsembleWitness (prior ctx) :=
  (stage ctx).project w

theorem project_header (w : EnsembleWitness (assembly ctx)) : (project ctx w).publicInput = w.publicInput :=
  (stage ctx).header w

/-- Projection preserves the actual raw ledger, including all zero-gated positions. -/
theorem project_ledger (w : EnsembleWitness (assembly ctx)) (ch : RawChannel SP1Field) (old : ch ∈ (prior ctx).channels) :
    (project ctx w).interactionsWith ch = w.interactionsWith ch :=
  (stage ctx).ledger w ch old

/-- The complete raw 125-table witness underlies every accepting 130-table witness. -/
theorem project_valid (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp) :
    (project ctx w).Constraints ∧ (project ctx w).InteractionsFit .logUp ∧ (project ctx w).Balanced .logUp :=
  (stage ctx).valid w (HintPeaks.lookupFree ctx) checked fit raw

end SP1Clean.Export.NativeShard.SpatialReads.Payload
