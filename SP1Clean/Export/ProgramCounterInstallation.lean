module

public import SP1Clean.Proofs.Chips.FixedProgramProvider.EventCount
public import ToClean.Air.ComponentReplacement
public import ToClean.Air.VerifierChannel
import ToClean.Air.WeightedCounterTable

/-! # Installing the event counter at the existing Program ROM slot

The installation replaces the identified ROM circuit in place, registers a fresh scalar
channel and appends one bounded counter table. The original table names, positions and
witness-generation modes are all carried into the installation.
-/

public section

open Clean

namespace SP1Clean.Export.ProgramCounterInstallation
open Circuit Air.Flat Semantics FixedProgramProvider

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 17 < p)] [Fact (2 < p)]
  {P : TypeMap} [ProvableType P]
  (base : Ensemble (ZMod p) P) (image : ProgramImage)
  (slot : TableSlot base.tables (Preprocessed.component image))

/-- The ensemble with ROM accounting installed before the counter table is appended. -/
@[expose] def decorated (name : String) (fresh : name ∉ base.channels.map (·.name)) : Ensemble (ZMod p) P :=
  let registered : Ensemble (ZMod p) P :=
    { base with
      channels := WeightedCounter.channel (ZMod p) name :: base.channels
      unique_channel_names := List.nodup_cons.mpr ⟨fresh,base.unique_channel_names⟩
      verifier_channels := fun _ used => List.mem_cons_of_mem _ (base.verifier_channels used)
      tables_channels := fun c mem _ used => List.mem_cons_of_mem _ (base.tables_channels c mem used) }
  registered.replaceComponent slot (EventCount.component name image) rfl (by
    change (EventCount.circuit (p := p) name image).channels ⊆ WeightedCounter.channel (ZMod p) name :: base.channels
    rw [EventCount.channels]
    have used : Channels.programChannel.toRaw ∈ base.channels := by
      apply base.tables_channels _ (List.getElem_mem slot.index.isLt)
      rw [slot.component_eq]
      change Channels.programChannel.toRaw ∈ (Preprocessed.circuit (p := p) image).channels
      rw [Preprocessed.circuit_channels]
      exact List.mem_cons_self
    simp [used])

omit [Fact (2 < p)] in
theorem table_names (name : String) (fresh : name ∉ base.channels.map (·.name)) :
    (decorated base image slot name fresh).tables.map (·.circuit.name) = base.tables.map (·.circuit.name) :=
  slot.set_names (EventCount.component name image) rfl

/-- The single bounded responder is installed alongside its weighted ROM sender. -/
@[expose] def install (name : String) (limit : ℕ)
    (fresh : name ∉ base.channels.map (·.name)) (newTable : name ∉ base.tables.map (·.circuit.name)) : Ensemble (ZMod p) P :=
  let old := decorated base image slot name fresh
  { old with
    tables := old.tables ++ [WeightedCounter.component name limit]
    unique_names := by
      have free : name ∉ old.tables.map (·.circuit.name) := (table_names base image slot name fresh).symm ▸ newTable
      have named : (WeightedCounter.component (p := p) name limit).circuit.name = name := rfl
      simpa only [List.map_append,List.map_cons,List.map_nil,List.concat_eq_append,named] using old.unique_names.concat free
    tables_channels := by
      intro t mem
      rcases List.mem_append.mp mem with prior | appended
      · exact old.tables_channels t prior
      obtain rfl := List.mem_singleton.mp appended
      change [WeightedCounter.channel (ZMod p) name] ⊆ _ :: _
      simp }

/-- The usual name is independent of the program, limits and public snapshots. The
freshness check also permits embedding the protocol in a larger ensemble that already
uses the preferred name. -/
@[expose] def name : String := VerifierChannel.freshName "sp1.native.program.event_count"
  (base.channels.map (·.name) ++ base.tables.map (·.circuit.name))

/-- Install the bounded physical protocol using only the typed ROM position and the
public limit. Every registry obligation is discharged inside the construction. -/
@[expose] def assembly (limit : ℕ) : Ensemble (ZMod p) P :=
  let fresh := VerifierChannel.freshName_not_mem "sp1.native.program.event_count"
    (base.channels.map (·.name) ++ base.tables.map (·.circuit.name))
  install base image slot (name base) limit
    (fun old => fresh (List.mem_append_left _ old)) (fun old => fresh (List.mem_append_right _ old))

/-- Exactly one extra table is needed independently of the original ROM height. -/
theorem table_count (limit : ℕ) : (assembly base image slot limit).tables.length = base.tables.length + 1 := by
  change (base.tables.set slot.index.val (EventCount.component (name base) image) ++
    [WeightedCounter.component (name base) limit]).length = _
  simp

end SP1Clean.Export.ProgramCounterInstallation
