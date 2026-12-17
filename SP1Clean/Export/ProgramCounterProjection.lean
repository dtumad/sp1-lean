module

public import SP1Clean.Export.ProgramCounterInstallation
public import ToClean.Air.AppendedBuild
public import ToClean.Air.EnsembleRelabel
import ToClean.Air.WeightedCounterTable

/-! # Transporting physical traces across the Program counter installation

All existing rows keep their constraint systems and original ledgers through the
in-place ROM decoration. The appended counter has no occurrences on a base channel.
Consequently projection recovers the original physical statement at its own heights.
-/

public section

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
abbrev recorded := decorated base image slot (name base) (channel_fresh base)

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

/-- The metered ROM and appended event counter leave every other registered slot intact. -/
@[expose] def retainedSlot (limit : ℕ) {c : Component (ZMod p)} (other : TableSlot base.tables c)
    (different : slot.index.val ≠ other.index.val) : TableSlot (assembly base image slot limit).tables c :=
  (appended base image slot limit).prefixSlot
    (other.setOther slot.index.val (EventCount.component (name base) image) different)

/-- Recover the original physical witness with its own canonical committed data. -/
@[expose] def project {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) : EnsembleWitness base :=
  (decoration base image slot).transport ((appended base image slot limit).project w)

/-- Removing the terminal counter and the ROM decoration preserves the public header. -/
theorem project_header {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) :
    (project base image slot w).publicInput = w.publicInput :=
  ((decoration base image slot).publicInput _).trans ((appended base image slot limit).publicInput w)

/-- Every earlier position retains its complete committed row arrays, including padding. -/
theorem project_rows {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) (i : Fin base.tables.length) :
    ((project base image slot w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length]; apply Nat.lt_of_lt_of_le _ (appended base image slot limit).prefix_length; rw [← (decoration base image slot).length]; exact i.isLt)).table := by
  exact ((decoration base image slot).rows _ i).trans ((appended base image slot limit).rows w ⟨i.val,(decoration base image slot).length ▸ i.isLt⟩)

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

/-- The original height bounds remain valid on the projected physical rows. -/
theorem project_fit {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) {balance : Balance (ZMod p)}
    (fit : w.InteractionsFit balance) : (project base image slot w).InteractionsFit balance := by
  intro ch old
  rw [project_ledger base image slot w ch old]
  exact fit ch (List.mem_cons_of_mem _ old)

/-- The original raw balance holds on the same projected rows. -/
theorem project_balance {limit : ℕ} (w : EnsembleWitness (assembly base image slot limit)) {balance : Balance (ZMod p)}
    (raw : w.Balanced balance) : (project base image slot w).Balanced balance := by
  intro ch old
  rw [project_ledger base image slot w ch old]
  exact raw ch (List.mem_cons_of_mem _ old)

/-- The original raw statement follows at the projected heights, using the same public
input and every literal original channel occurrence for both fit and balance. -/
theorem project_statement {limit : ℕ} (free : LookupFree base.tables)
    {header : P (ZMod p)} {heights : List ℕ} {balance : Balance (ZMod p)}
    (accepted : (assembly base image slot limit).Statement balance header heights) :
    ∃ originalHeights, base.Statement balance header originalHeights := by
  obtain ⟨sized,w,publicAt,rfl,checked,balanced⟩ := accepted
  let prior := project base image slot w
  have fit := (w.interactionsFit_iff balance).mp sized
  exact ⟨prior.heights,(prior.interactionsFit_iff balance).mpr (project_fit base image slot w fit),prior,
    publicAt,rfl,project_constraints base image slot w free checked,project_balance base image slot w balanced⟩

/-- The original ROM slot after adding the event-count publication. -/
def recordedSlot : TableSlot (recorded base image slot).tables (EventCount.component (name base) image) :=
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
  exact ⟨budget.table w,budget.table_component w,budget.table_constraints w checked,by simpa only [project,List.map_map,Function.comp_def,ch] using funded⟩

end SP1Clean.Export.ProgramCounterInstallation
