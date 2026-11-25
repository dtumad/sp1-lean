import SP1Clean.Export.ProgramCounterInstallation
import ToClean.Air.AppendedBuild
import ToClean.Air.EnsembleRelabel

/-! # Transporting physical traces across the Program counter installation

All existing rows keep their constraint systems and original ledgers through the
in-place ROM decoration. The appended counter has no occurrences on a base channel.
Consequently projection recovers the original physical statement at its own heights.
-/

namespace SP1Clean.Export.ProgramCounterInstallation
open Circuit Air.Flat Semantics FixedProgramProvider

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)] [Fact (2 < p)]
  {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (image : ProgramImage)
  (slot : TableSlot base.tables (Preprocessed.component image))

omit [Fact (2 ^ 17 < p)] [Fact (2 < p)] in
private theorem channel_fresh : name base ∉ base.channels.map (·.name) :=
  fun old => VerifierChannel.freshName_not_mem _ _ (List.mem_append_left _ old)

private abbrev recorded := decorated base image slot (name base) (channel_fresh base)

omit [Fact (2 ^ 17 < p)] [Fact (2 < p)] in
private theorem distinct (ch : RawChannel (ZMod p)) (prior : ch ∈ base.channels) :
    ch ≠ WeightedCounter.channel (ZMod p) (name base) := by
  rintro rfl
  exact channel_fresh base (List.mem_map_of_mem prior)

omit [Fact (2 < p)] in
/-- The in-place change is reversible on complete physical rows and every base channel. -/
theorem decoration : Ensemble.SameRows (fun ch => ch ∈ base.channels) base (recorded base image slot) :=
  Ensemble.SameRows.ofDecoration _ _ _ (List.length_set ..) rfl (by
    intro i
    let replacement := EventCount.component (p := p) (name base) image
    have inside : i.val < (base.tables.set slot.index.val replacement).length := by
      simpa only [List.length_set] using i.isLt
    change Component.SameRows (fun ch => ch ∈ base.channels) base.tables[i.val]
      ((base.tables.set slot.index.val replacement)[i.val]'inside)
    rw [List.getElem_set inside]
    split
    next here =>
      have pos : i = slot.index := Fin.ext here.symm
      subst i
      rw [slot.component_eq]
      have same := (EventCount.sameRows (p := p) (name base) image).symm
      exact ⟨same.name,same.width,same.fixed,same.constraints,same.lookups,fun ch member => same.interactions ch (distinct base ch member)⟩
    next => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩)

/-- The final slot is precisely the bounded preallocated counter. -/
theorem appended (limit : ℕ) : Ensemble.AppendedTables (recorded base image slot) (assembly base image slot limit)
    [WeightedCounter.component (name base) limit] := ⟨rfl,rfl⟩

/-- Recover the original physical witness with its own canonical committed data. -/
def project {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) : EnsembleWitness base :=
  (decoration base image slot).transport ((appended base image slot limit).project w)

/-- Every previously registered channel retains its complete signed ledger. -/
theorem project_ledger {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit))
    (ch : RawChannel (ZMod p)) (prior : ch ∈ base.channels) :
    (project base image slot w).interactionsWith ch = w.interactionsWith ch := by
  unfold project
  rw [(decoration base image slot).ledger _ ch prior]
  symm
  apply (appended base image slot limit).ledger_of_silent
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  change ch ∉ [WeightedCounter.channel (ZMod p) (name base)]
  simpa only [List.mem_singleton] using distinct base ch prior

/-- The recovered rows pass the original checks when those checks use only locally
constrained AIR expressions, as the native shard does. -/
theorem project_constraints {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) (free : LookupFree base.tables)
    (checked : w.Constraints) : (project base image slot w).Constraints :=
  (decoration base image slot).constraints _ ((appended base image slot limit).constraints w
    ((decoration base image slot).lookupFree free) checked)

/-- The original raw statement follows at the projected heights, using the same public
input and every literal original channel occurrence for both fit and balance. -/
theorem project_statement {limit : ℕ} (free : LookupFree base.tables)
    {header : P (ZMod p)} {heights : List ℕ} {balance : Balance (ZMod p)}
    (accepted : (assembly base image slot limit).Statement balance header heights) :
    ∃ originalHeights, base.Statement balance header originalHeights := by
  obtain ⟨sized,w,publicAt,rfl,checked,balanced⟩ := accepted
  let prior := project base image slot w
  have fit := (w.interactionsFit_iff balance).mp sized
  have fund (ch : RawChannel (ZMod p)) (old : ch ∈ base.channels) :
      ch ∈ (assembly base image slot limit).channels := List.mem_cons_of_mem _ old
  refine ⟨prior.heights,(prior.interactionsFit_iff balance).mpr ?_,prior,publicAt,rfl,
    project_constraints base image slot w free checked,?_⟩
  · intro ch old
    rw [show prior.interactionsWith ch = _ from project_ledger base image slot w ch old]
    exact fit ch (fund ch old)
  · intro ch old
    rw [show prior.interactionsWith ch = _ from project_ledger base image slot w ch old]
    exact balanced ch (fund ch old)

end SP1Clean.Export.ProgramCounterInstallation
