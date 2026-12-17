module

public import SP1Clean.Export.CumulativeInstallation
public import ToClean.Air.EnsembleRelabel

/-! # Retaining the original shard under shared resource accounting

The new WRITE occurrence occupies the original dispatcher. Every prior row, constraint,
and signed channel ledger projects to the earlier public verifier at its own height.
Only this dispatcher can issue the new clocked charges.
-/

public section

namespace SP1Clean.Export.CumulativeInstallation
open Circuit Air.Flat CumulativeBudget WriteEffects
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (slot : TableSlot base.tables dispatchComponent)

omit [Fact (2^17 < p)] in
theorem names_distinct : (names base).charges ≠ (names base).totals :=
  (Names.fresh_names _).2.2.symm

omit [Fact (2^17 < p)] in
/-- Neither accounting channel aliases a channel already installed on the input verifier. -/
theorem old_distinct (ch : RawChannel (ZMod p)) (old : ch ∈ base.channels) :
    ch ≠ (chargeChannel (names base)).toRaw ∧ ch ≠ (stateChannel (names base)).toRaw := by
  obtain ⟨freshCharge,freshState,_⟩ := Names.fresh_names (base.channels.map (·.name) ++ base.tables.map (·.circuit.name))
  have present := List.mem_append_left (base.tables.map (·.circuit.name)) (List.mem_map_of_mem (f := RawChannel.name) old)
  constructor
  · rintro rfl
    exact freshCharge present
  · rintro rfl
    exact freshState present

/-- Marking the actual dispatcher is reversible on complete rows and old channels. -/
theorem retained : Ensemble.SameRows (fun ch => ch ∈ base.channels) base (marked base slot) :=
  Ensemble.SameRows.ofDecoration _ _ _ (List.length_set ..) rfl (by
    intro i
    let replacement := ReadSource.component (p := p) (names base)
    have inside : i.val < (base.tables.set slot.index.val replacement).length := by simpa only [List.length_set] using i.isLt
    change Component.SameRows (fun ch => ch ∈ base.channels) base.tables[i.val]
      ((base.tables.set slot.index.val replacement)[i.val]'inside)
    rw [List.getElem_set inside]
    split
    next here =>
      have pos : i = slot.index := Fin.ext here.symm
      subst i
      rw [slot.component_eq]
      have same := (ReadSource.sameRows (p := p) (names base)).symm
      exact ⟨same.name,same.width,same.fixed,same.constraints,same.lookups,fun ch member => same.interactions ch (old_distinct base ch member).1⟩
    next => exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩)

/-- Recover the earlier public verifier witness from the same rows. -/
@[expose] def project {n : ℕ} {limits : Vector ℕ n} {fits : n < UInt64.size} (w : EnsembleWitness (assembly base slot limits fits)) : EnsembleWitness base :=
  (retained base slot).transport ((appended base slot limits fits).project w)

variable {n : ℕ} {limits : Vector ℕ n} {fits : n < UInt64.size}

/-- Removing the resource rows and the dispatcher decoration preserves the public header. -/
theorem project_header (w : EnsembleWitness (assembly base slot limits fits)) :
    (project base slot w).publicInput = w.publicInput :=
  ((retained base slot).publicInput _).trans ((appended base slot limits fits).publicInput w)

/-- Every earlier position retains its complete committed row arrays, including padding. -/
theorem project_rows (w : EnsembleWitness (assembly base slot limits fits)) (i : Fin base.tables.length) :
    ((project base slot w).tables[i.val]'(by rw [← EnsembleWitness.same_length]; exact i.isLt)).table =
      (w.tables[i.val]'(by rw [← w.same_length]; apply Nat.lt_of_lt_of_le _ (appended base slot limits fits).prefix_length; rw [← (retained base slot).length]; exact i.isLt)).table := by
  exact ((retained base slot).rows _ i).trans ((appended base slot limits fits).rows w ⟨i.val,(retained base slot).length ▸ i.isLt⟩)

theorem suffix_silent (ch : RawChannel (ZMod p)) (old : ch ∈ base.channels) :
    ∀ c ∈ extra base limits fits, ch ∉ c.circuit.channels := by
  obtain ⟨a,b⟩ := old_distinct base ch old
  intro c m
  rcases List.mem_cons.mp m with rfl | last
  · change ch ∉ [(chargeChannel (names base)).toRaw,(stateChannel (names base)).toRaw,
      (chargeChannel (names base)).toRaw,(stateChannel (names base)).toRaw]
    simp [a,b]
  · obtain rfl := List.mem_singleton.mp last
    change ch ∉ [(stateChannel (names base)).toRaw,(stateChannel (names base)).toRaw]
    simp [b]

theorem project_ledger (w : EnsembleWitness (assembly base slot limits fits)) (ch : RawChannel (ZMod p)) (old : ch ∈ base.channels) :
    (project base slot w).interactionsWith ch = w.interactionsWith ch := by
  unfold project
  rw [(retained base slot).ledger _ ch old]
  exact ((appended base slot limits fits).ledger_of_silent w ch (suffix_silent base ch old)).symm

theorem project_constraints (w : EnsembleWitness (assembly base slot limits fits)) (free : LookupFree base.tables) (checked : w.Constraints) :
    (project base slot w).Constraints :=
  (retained base slot).constraints _ ((appended base slot limits fits).constraints w ((retained base slot).lookupFree free) checked)

theorem project_fit (w : EnsembleWitness (assembly base slot limits fits)) {balance : Balance (ZMod p)}
    (fit : w.InteractionsFit balance) : (project base slot w).InteractionsFit balance := by
  intro ch old
  rw [project_ledger base slot w ch old]
  exact fit ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))

theorem project_balance (w : EnsembleWitness (assembly base slot limits fits)) {balance : Balance (ZMod p)}
    (raw : w.Balanced balance) : (project base slot w).Balanced balance := by
  intro ch old
  rw [project_ledger base slot w ch old]
  exact raw ch (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))

/-- The original dispatcher slot after adding the read-charge publication. -/
def markedSlot : TableSlot (marked base slot).tables (ReadSource.component (names base)) :=
  slot.setSelf _

/-- Marking the dispatcher preserves all other physical roles at their original indices. -/
@[expose] def markedOther {c : Component (ZMod p)} (other : TableSlot base.tables c)
    (different : slot.index.val ≠ other.index.val) : TableSlot (marked base slot).tables c :=
  other.setOther slot.index.val (ReadSource.component (names base)) different

/-- Read the exact published charge of every original row, retaining duplicates and zero gates. -/
@[expose] def sourceRows (w : EnsembleWitness base) : List (ReadSource.Input (ZMod p)) :=
  let t := slot.table w
  t.table.map fun row => valueFromOffset ReadSource.Input 0 (t.environment row)

theorem verifier_silent (ch : RawChannel (ZMod p)) (fresh : ∀ x ∈ base.channels, x ≠ ch) (w : EnsembleWitness (marked base slot)) :
    w.verifierInteractionsWith ch = [] := by
  have quiet : base.verifierOperations.interactionsWith ch = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i member
    change i ∈ base.verifier.operations.circuitOperations.interactions at member
    rw [Verifier.Operations.circuitOperations_interactions] at member
    simpa using fresh i.channel (base.verifier_channels (Verifier.Operations.channel_mem_of_mem_interactions member))
  exact congrArg (List.map (AbstractInteraction.eval w.data.publicEnvironment)) quiet

attribute [local irreducible] valueFromOffset ReadSource.receipt

theorem issued_ledger (w : EnsembleWitness (marked base slot)) :
    w.interactionsWith (chargeChannel (names base)).toRaw =
      (sourceRows base slot ((retained base slot).transport w)).map
      (fun r => (chargeChannel (names base)).pushedIfValue r.2 (ReadSource.receipt r.1)) := by
  let ch := (chargeChannel (p := p) (names base)).toRaw
  let old := slot.table ((retained base slot).transport w)
  let picked := markedSlot base slot
  let new := picked.table w
  have source := picked.sole_ledger w ch (verifier_silent base slot _ (fun c m => (old_distinct base c m).1) w) (by
    intro j other
    change j.val ≠ slot.index.val at other
    let replacement := ReadSource.component (p := p) (names base)
    have inside : j.val < (base.tables.set slot.index.val replacement).length := j.isLt
    change ch ∉ ((base.tables.set slot.index.val replacement)[j.val]'inside).circuit.channels
    rw [List.getElem_set_ne (Ne.symm other) inside]
    exact fun m => (old_distinct base ch (base.tables_channels _ (List.getElem_mem _) m)).1 rfl)
  have rows : old.table = new.table := (retained base slot).rows w slot.index
  have data : old.data = new.data := (((retained base slot).transport w).same_data _ (slot.table_mem _)).trans
    (((retained base slot).data w).trans (w.same_data _ (picked.table_mem w)).symm)
  have silent : ch ∉ (dispatchComponent (p := p)).circuit.channels := by
    intro m
    have prior : ch ∈ base.channels := by
      apply base.tables_channels _ (List.getElem_mem slot.index.isLt)
      rwa [slot.component_eq]
    exact (old_distinct base ch prior).1 rfl
  rw [source]
  change new.interactionsWith ch = (old.table.map fun row => valueFromOffset ReadSource.Input 0 (old.environment row)).map
    (fun r => (chargeChannel (names base)).pushedIfValue r.2 (ReadSource.receipt r.1))
  simp only [Table.interactionsWith,Table.environment,List.map_map,Function.comp_def,rows,data]
  rw [List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  rw [show new.component = _ from picked.table_component w]
  exact ReadSource.issued (names base) _ silent

end SP1Clean.Export.CumulativeInstallation
