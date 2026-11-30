import SP1Clean.Proofs.Operations.CumulativeReadSource
import ToClean.Air.ComponentReplacement
import ToClean.Air.AppendedBuild

/-! # Installation of shared native cumulative accounting

The guarded WRITE dispatcher keeps its original slot and acquires a charge publication.
One shared addition component and one verifier-fixed resource registry follow the old
tables. The base public verifier and all earlier registry entries are preserved.
-/

namespace SP1Clean.Export.CumulativeInstallation
open Circuit Air.Flat CumulativeBudget WriteEffects
variable {p : ℕ} [Fact p.Prime] [Fact (2^17 < p)] {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (slot : TableSlot base.tables dispatchComponent)

/-- The new component and channel names are fresh against both original registries. -/
def names : Names := Names.fresh (base.channels.map (·.name) ++ base.tables.map (·.circuit.name))

omit [Fact (2^17 < p)] in
private theorem fresh :
    (names base).charges ∉ base.channels.map (·.name) ∧ (names base).charges ∉ base.tables.map (·.circuit.name) ∧
    (names base).totals ∉ base.channels.map (·.name) ∧ (names base).totals ∉ base.tables.map (·.circuit.name) ∧
    (names base).totals ≠ (names base).charges := by
  obtain ⟨a,b,ne⟩ := Names.fresh_names (base.channels.map (·.name) ++ base.tables.map (·.circuit.name))
  exact ⟨fun m => a (List.mem_append_left _ m),fun m => a (List.mem_append_right _ m),
    fun m => b (List.mem_append_left _ m),fun m => b (List.mem_append_right _ m),ne⟩

/-- Register the two shared ledgers, preserving the old verifier and every original channel. -/
def registered : Ensemble (ZMod p) P :=
  { base with
    channels := (stateChannel (names base)).toRaw :: (chargeChannel (names base)).toRaw :: base.channels
    unique_channel_names := List.nodup_cons.mpr ⟨(by
      change (names base).totals ∉ (names base).charges :: base.channels.map (·.name)
      simpa only [List.mem_cons,not_or] using And.intro (fresh base).2.2.2.2 (fresh base).2.2.1),
      List.nodup_cons.mpr ⟨(fresh base).1,base.unique_channel_names⟩⟩
    verifier_channels := fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (base.verifier_channels m))
    tables_channels := fun t m _ used => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (base.tables_channels t m used)) }

/-- Only the identified dispatcher gains a clocked charge. -/
def marked : Ensemble (ZMod p) P :=
  (registered base).replaceComponent slot (ReadSource.component (names base)) rfl (by
    intro ch used
    rw [ReadSource.channels] at used
    rcases List.mem_append.mp used with retained | extra
    · apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ _)
      apply base.tables_channels _ (List.getElem_mem slot.index.isLt)
      rwa [slot.component_eq]
    · obtain rfl := List.mem_singleton.mp extra
      exact List.mem_cons_of_mem _ List.mem_cons_self)

private theorem marked_names : (marked base slot).tables.map (·.circuit.name) = base.tables.map (·.circuit.name) := by
  change (base.tables.set slot.index.val (ReadSource.component (names base))).map _ = _
  rw [List.map_set]
  have same : (ReadSource.component (p := p) (names base)).circuit.name = base.tables[slot.index.val].circuit.name := by
    rw [slot.component_eq]; rfl
  rw [same,← List.getElem_map (f := fun t : Component (ZMod p) => t.circuit.name),List.set_getElem_self]
  simp

/-- The same two new components serve the entire fixed resource registry. -/
def extra {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) : List (Component (ZMod p)) :=
  [additionComponent (names base),terminalComponent (names base) limits fits]

/-- Mark the original dispatcher and append the shared addition and fixed terminal components. -/
def assembly {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) : Ensemble (ZMod p) P :=
  let old := marked base slot
  { old with
    tables := old.tables ++ extra base limits fits
    unique_names := by
      rw [List.map_append,List.nodup_append]
      have none := fresh base
      refine ⟨old.unique_names,?_,?_⟩
      · change [(names base).charges,(names base).totals].Nodup
        simp [Ne.symm none.2.2.2.2]
      · intro a ma b mb eq
        subst b
        change a ∈ [(names base).charges,(names base).totals] at mb
        change a ∈ (marked base slot).tables.map _ at ma
        rw [marked_names] at ma
        rcases List.mem_cons.mp mb with rfl | singleton
        · exact none.2.1 ma
        · obtain rfl := List.mem_singleton.mp singleton
          exact none.2.2.2.1 ma
    tables_channels := by
      intro table member
      rcases List.mem_append.mp member with prior | added
      · exact old.tables_channels table prior
      rcases List.mem_cons.mp added with rfl | last
      · change _ ⊆ (stateChannel (names base)).toRaw :: (chargeChannel (names base)).toRaw :: base.channels
        intro ch used
        change ch ∈ [_,_,_,_] at used
        simp only [List.mem_cons] at used ⊢
        tauto
      · obtain rfl := List.mem_singleton.mp last
        intro ch used
        change ch ∈ [(stateChannel (names base)).toRaw] ++ [(stateChannel (names base)).toRaw] at used
        change ch ∈ (stateChannel (names base)).toRaw :: _
        simp_all }

theorem appended {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) :
    Ensemble.AppendedTables (marked base slot) (assembly base slot limits fits) (extra base limits fits) := ⟨rfl,rfl⟩

theorem table_count {n : ℕ} (limits : Vector ℕ n) (fits : n < UInt64.size) :
    (assembly base slot limits fits).tables.length = base.tables.length + 2 := by
  change (base.tables.set _ _ ++ [_,_]).length = _
  simp

end SP1Clean.Export.CumulativeInstallation
