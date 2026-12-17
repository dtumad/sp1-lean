module

public import SP1Clean.Native.Chips.HaltPaddingChip
public import ToClean.Air.ComponentReplacement

/-! # Installing the padding-only legacy HALT table

The typed slot identifies the legacy HALT component before adding its zero-selector assertion.
Projection retains every physical row, channel and public input. Its complete canonical data
is unchanged because the wrapper retains the original table name and input layout.
-/

public section

namespace SP1Clean.Soundness.HaltPadding

open Circuit Air.Flat

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)]
  {PublicIO : TypeMap} [ProvableType PublicIO]

@[expose] def install (ens : Ensemble (ZMod p) PublicIO)
    (slot : TableSlot ens.tables HaltPaddingChip.original) : Ensemble (ZMod p) PublicIO :=
  ens.replaceComponent slot HaltPaddingChip.component rfl (by
    change HaltPaddingChip.original.circuit.channels ⊆ ens.channels
    apply ens.tables_channels
    rw [← slot.component_eq]
    exact List.getElem_mem _)

/-- The strengthened HALT occupies the same physical slot as the legacy component. -/
@[expose] def paddedSlot (ens : Ensemble (ZMod p) PublicIO)
    (slot : TableSlot ens.tables HaltPaddingChip.original) :
    TableSlot (install ens slot).tables HaltPaddingChip.component :=
  slot.setSelf _

variable {ens : Ensemble (ZMod p) PublicIO} {slot : TableSlot ens.tables HaltPaddingChip.original}
variable (witness : EnsembleWitness (install ens slot))

theorem bound : slot.index.val < witness.tables.length := by
  rw [← witness.same_length]
  exact (paddedSlot ens slot).index.isLt

theorem table_component :
    (witness.tables[slot.index.val]'(bound witness)).component = HaltPaddingChip.component :=
  (paddedSlot ens slot).table_component witness

/-- Erase only the added assertion, retaining the complete physical table. -/
@[expose] def project : EnsembleWitness ens :=
  EnsembleWitness.ofCanonicalTables ens
    (witness.tables.set slot.index.val
      ((witness.tables[slot.index.val]'(bound witness)).withComponent HaltPaddingChip.original
        (by rw [table_component]; rfl) (by rw [table_component]; rfl)
        (by rw [table_component]; rfl) (by rw [table_component]; rfl)))
    witness.publicInput (by
      rw [List.map_set, Table.withComponent_component, witness.tables_map_component]
      change (ens.tables.set slot.index.val HaltPaddingChip.component).set slot.index.val
        HaltPaddingChip.original = ens.tables
      rw [List.set_set]
      simpa only [slot.component_eq] using List.set_getElem_self slot.index.isLt) (by
      apply witness.same_data_set ⟨slot.index.val, bound witness⟩
      · change HaltPaddingChip.original.circuit.name =
          (witness.tables[slot.index.val]'(bound witness)).component.circuit.name
        rw [table_component]; rfl
      · intro arity; rfl
      · exact witness.same_data (witness.tables[slot.index.val]'(bound witness)) (List.getElem_mem _))

/-- Both circuits expose exactly the same derived entry at the same registered name. -/
@[simp] theorem project_data : (project witness).data = witness.data := by
  change deriveProverData (witness.tables.set slot.index.val _) _ = witness.data
  unfold deriveProverData EnsembleWitness.data
  congr 1
  apply deriveTables_set witness.tables ⟨slot.index.val, bound witness⟩
  · change HaltPaddingChip.original.circuit.name =
      (witness.tables[slot.index.val]'(bound witness)).component.circuit.name
    rw [table_component]
    rfl
  · intro arity
    rfl

@[simp] theorem project_publicInput : (project witness).publicInput = witness.publicInput := rfl

/-- Erasing the padding-only assertion preserves every physical array, including the
reinterpreted HALT row at the designated slot. -/
theorem project_rows : (project witness).tables.map Table.table = witness.tables.map Table.table := by
  change (witness.tables.set slot.index.val _).map Table.table = _
  rw [List.map_set]
  have h : slot.index.val < (witness.tables.map Table.table).length := by simpa only [List.length_map] using bound witness
  change (witness.tables.map Table.table).set slot.index.val (witness.tables[slot.index.val]'(bound witness)).table = _
  have atCell : (witness.tables.map Table.table)[slot.index.val] = (witness.tables[slot.index.val]'(bound witness)).table := List.getElem_map Table.table
  rw [← atCell]
  exact List.set_getElem_self h

/-- Every projected legacy row has an inactive selector, even when its cells are
decoded using the data of a smaller execution witness. -/
theorem projected_inactive (checked : witness.Constraints) (physical : Array (ZMod p))
    (member : physical ∈ (slot.table (project witness)).table) (data : ProverData (ZMod p)) :
    (valueFromOffset HaltChip.Inputs 0 (Environment.fromArray physical data)).is_real = 0 := by
  let installed := paddedSlot ens slot
  have projected := slot.rows_lookup (project witness)
  rw [project_rows] at projected
  have same := Option.some.inj (projected.symm.trans (installed.rows_lookup witness))
  rw [same] at member
  have valid := installed.table_constraints witness checked physical member
  rw [installed.table_component witness] at valid
  have zero := ((HaltPaddingChip.constraints _).mp valid).2
  have input := ProvableType.valueFromOffset_congr HaltChip.Inputs 0
    (env := Environment.fromArray physical data)
    (env' := (installed.table witness).environment physical) (fun _ _ => rfl)
  exact (congrArg HaltChip.Inputs.is_real input).trans zero

theorem constraints (checked : witness.Constraints) : (project witness).Constraints := by
  rw [EnsembleWitness.Constraints]
  intro table member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact checked table old
  · apply Table.withComponent_constraints_of
    · rw [table_component]
      exact fun env valid => ((HaltPaddingChip.constraints env).mp valid).1
    · exact checked _ (List.getElem_mem _)

theorem interactions (channel : RawChannel (ZMod p)) :
    (project witness).interactionsWith channel = witness.interactionsWith channel := by
  have row := Table.withComponent_interactions (witness.tables[slot.index.val]'(bound witness))
    HaltPaddingChip.original (by rw [table_component]; rfl) (by rw [table_component]; rfl)
        (by rw [table_component]; rfl) (by rw [table_component]; rfl)
    channel (by rw [table_component, HaltPaddingChip.interactions])
  simp only [EnsembleWitness.interactionsWith, EnsembleWitness.verifierInteractionsWith,
    EnsembleWitness.toTables, Tables.interactionsWith, project_data]
  change ens.verifierOperations.interactionValuesWith channel _ ++
      (witness.tables.set slot.index.val _).flatMap (·.interactionsWith channel) =
    ens.verifierOperations.interactionValuesWith channel _ ++
      witness.tables.flatMap (·.interactionsWith channel)
  congr 1
  rw [List.flatMap, List.map_set, row, ← List.getElem_map (l := witness.tables) (i := slot.index.val)
    (f := fun table : Table (ZMod p) => table.interactionsWith channel), List.set_getElem_self]
  · rfl
  · simpa only [List.length_map] using bound witness

theorem balancedChannel (channel : RawChannel (ZMod p)) (balance : witness.BalancedChannel channel) :
    (project witness).BalancedChannel channel := by
  change BalancedInteractions ((project witness).interactionsWith channel)
  rw [interactions]
  exact balance

theorem balanced (balance : witness.BalancedChannels) : (project witness).BalancedChannels :=
  fun channel member => balancedChannel witness channel (balance channel member)

theorem drop_tables (count : ℕ) (after : slot.index.val < count) :
    (project witness).tables.drop count = witness.tables.drop count :=
  List.drop_set_of_lt after

end SP1Clean.Soundness.HaltPadding
