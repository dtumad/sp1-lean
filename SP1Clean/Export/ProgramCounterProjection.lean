module

public import SP1Clean.Export.ProgramCounterInstallation
import ToClean.Air.WeightedCounterTable

/-! # Transporting physical traces across the Program counter installation

All existing rows keep their constraint systems and original ledgers through the
in-place ROM decoration. The appended counter has no occurrences on a base channel.
Consequently projection recovers the original physical statement at its own heights.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.ProgramCounterInstallation
open Circuit Air.Flat Semantics FixedProgramProvider

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)] [Fact (2 < p)]
  {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (image : ProgramImage)
  (slot : TableSlot base.tables (Preprocessed.component image))

omit [Fact (2 ^ 17 < p)] [Fact (2 < p)] in
private theorem channel_fresh : name base ∉ base.channels.map (·.name) :=
  fun old => VerifierChannel.freshName_not_mem _ _ (List.mem_append_left _ old)

/-- The accounting ROM replaces the old slot while all original channels remain registered. -/
abbrev recorded := decorated base image slot (name base) (by exact channel_fresh base)

omit [Fact (2 ^ 17 < p)] [Fact (2 < p)] in
private theorem distinct (ch : RawChannel (ZMod p)) (prior : ch ∈ base.channels) :
    ch ≠ WeightedCounter.channel (ZMod p) (name base) := by
  rintro rfl
  exact channel_fresh base (List.mem_map_of_mem prior)

omit [Fact (2 < p)] in
/-- The in-place change is reversible on complete physical rows and every base channel. -/
theorem decoration : Ensemble.SameRows (fun ch => ch ∈ base.channels) base (recorded base image slot) :=
  Ensemble.SameRows.ofSet base (recorded base image slot) slot
    ((EventCount.sameRows (p := p) (name base) image).symm.restrict (distinct base)) rfl rfl

/-- The final slot is precisely the bounded preallocated counter. -/
theorem appended (limit : ℕ) : Ensemble.AppendedTables (recorded base image slot) (assembly base image slot limit)
    [WeightedCounter.component (name base) limit] := ⟨rfl,rfl⟩

/-- The metered ROM and appended event counter leave every other registered slot intact. -/
@[expose] def retainedSlot (limit : ℕ) {c : Component (ZMod p)} (other : TableSlot base.tables c)
    (different : slot.index.val ≠ other.index.val) : TableSlot (assembly base image slot limit).tables c :=
  (appended base image slot limit).prefixSlot
    (other.setOther slot.index.val (EventCount.component (name base) image) different)

omit [Fact (2 ^ 17 < p)] in
/-- The single added table uses only the fresh event-counter channel. -/
theorem suffix_silent (limit : ℕ) (ch : RawChannel (ZMod p)) (prior : ch ∈ base.channels) :
    ∀ c ∈ [WeightedCounter.component (name base) limit], ch ∉ c.circuit.channels := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  change ch ∉ [WeightedCounter.channel (ZMod p) (name base)]
  simpa only [List.mem_singleton] using distinct base ch prior

/-- Undo the ROM decoration and erase the counter while retaining every old ledger. -/
theorem stage {limit : ℕ} :
    Ensemble.StageProjection base (recorded base image slot) (assembly base image slot limit)
      (fun ch => ch ∈ base.channels) [WeightedCounter.component (name base) limit] where
  preserved := decoration base image slot
  appended := appended base image slot limit
  registered := fun _ h => List.mem_cons_of_mem _ h
  retained := fun _ h => h
  silent := suffix_silent base limit

/-- Recover the original physical witness with its own canonical committed data. -/
@[expose] def project {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) : EnsembleWitness base :=
  (stage base image slot).project w

/-- The original ROM slot after adding the event-count publication. -/
@[expose] def recordedSlot : TableSlot (recorded base image slot).tables (EventCount.component (name base) image) :=
  slot.setSelf _

include slot in
omit [Fact (2 < p)] in
private theorem program_registered : Channels.programChannel.toRaw ∈ base.channels := by
  apply base.tables_channels _ (List.getElem_mem slot.index.isLt)
  rw [slot.component_eq]
  change Channels.programChannel.toRaw ∈ (Preprocessed.circuit (p := p) image).channels
  rw [Preprocessed.circuit_channels]
  exact List.mem_cons_self

omit [Fact (2 < p)] in
/-- The in-place ROM decoration contributes precisely the signed weights of its original Program rows. -/
theorem recorded_ledger (w : EnsembleWitness (recorded base image slot)) :
    w.interactionsWith (WeightedCounter.channel (ZMod p) (name base)) =
      ((slot.table ((decoration base image slot).transport w)).interactionsWith Channels.programChannel.toRaw).map
        (fun i => WeightedCounter.occurrence (name base) .push i.signedMult) := by
  let ch := WeightedCounter.channel (ZMod p) (name base)
  let old := slot.table ((decoration base image slot).transport w)
  let picked := recordedSlot base image slot
  let new := picked.table w
  have verifier : w.verifierInteractionsWith ch = [] := by
    have quiet : base.verifierOperations.interactionsWith ch = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i member
      change i ∈ base.verifier.operations.circuitOperations.interactions at member
      rw [Verifier.Operations.circuitOperations_interactions] at member
      simpa using (distinct base i.channel (base.verifier_channels (Verifier.Operations.channel_mem_of_mem_interactions member)))
    exact congrArg (List.map (AbstractInteraction.eval w.data.publicEnvironment)) quiet
  have source := picked.sole_ledger w ch verifier (by
    intro j other
    change j.val ≠ slot.index.val at other
    let replacement := EventCount.component (p := p) (name base) image
    have inside : j.val < (base.tables.set slot.index.val replacement).length := j.isLt
    change ch ∉ ((base.tables.set slot.index.val replacement)[j.val]'inside).circuit.channels
    rw [List.getElem_set_ne (Ne.symm other) inside]
    exact fun used => channel_fresh base (List.mem_map_of_mem (f := RawChannel.name) (base.tables_channels _ (List.getElem_mem _) used)))
  have rows : old.table = new.table := (decoration base image slot).rows w slot.index
  have data : old.data = new.data := (((decoration base image slot).transport w).same_data _ (slot.table_mem _)).trans
    (((decoration base image slot).data w).trans (w.same_data _ (picked.table_mem w)).symm)
  change w.interactionsWith ch = (old.interactionsWith Channels.programChannel.toRaw).map _
  rw [source]
  change new.interactionsWith ch = _
  simp only [Table.interactionsWith,Table.environment,List.map_flatMap,rows,data]
  apply List.flatMap_congr
  intro row _
  rw [show new.component = _ from picked.table_component w,show old.component = _ from slot.table_component _]
  exact EventCount.added_program_weight (name base) image (Ne.symm (distinct base _ (program_registered base image slot))) _

private def counterSlot (limit : ℕ) : TableSlot (assembly base image slot limit).tables
    (WeightedCounter.component (name base) limit) :=
  (TableSlot.ofIndex [WeightedCounter.component (p := p) (name base) limit] ⟨0,by simp⟩).appendRight
    (recorded base image slot).tables

/-- On the very same projected witness, the total weight of the original Program table
satisfies the public natural bound. All counted additions and the one negative total
come from registered constrained physical rows. -/
theorem project_program_budget {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit))
    (checked : w.Constraints) (raw : w.Balanced .logUp) :
    (((slot.table (project base image slot w)).interactionsWith Channels.programChannel.toRaw).map Interaction.signedMult).sum.val ≤ limit := by
  let ch := WeightedCounter.channel (ZMod p) (name base)
  let budget := counterSlot base image slot limit
  have funded : LogUpBalanced (w.interactionsWith ch) := raw _ List.mem_cons_self
  rw [(appended base image slot limit).ledger_first w ch budget (by rfl) rfl (by simp), recorded_ledger] at funded
  apply (WeightedCounter.physical_iff (name base) limit _).mp
  exact ⟨budget.table w,budget.table_component w,budget.table_constraints w checked,by simpa only [project, Ensemble.StageProjection.project, List.map_map, Function.comp_def, ch] using funded⟩

end SP1Clean.Export.ProgramCounterInstallation
