module

public import SP1Clean.Export.NativeShardBoundary
public import SP1Clean.Export.WriteMixedFixedResources

/-! # Rebuilding the installed snapshot memberships and target checkers

The two initial fixed providers, two target checkers, and two target fixed providers
read the same boundary-key inventory. Their canonical positions are part of the original
118-table registry. The four fixed providers count the actual client rows at both endpoints.
-/

public section

namespace SP1Clean.Export.NativeShard.SnapshotClients

open Circuit Air.Flat TraceGen Semantics Soundness Machine FormalModel.Shard
open WriteProbe.SparseBoundary WriteSourceRegistry
private abbrev Resource := WriteMixedFixedResources.Index

/-- The physical source bank, target checker and target bank for each of registers and RAM. -/
inductive Role where
  | source | check | target
  deriving DecidableEq

/-- The corresponding component in the original fixed-resource registry. -/
def Role.resource : Role → Bool → Resource
  | .source, ram => .initial ram
  | .check, ram => .check ram
  | .target, ram => .final ram

/-- Physical selection delegates to the original fixed-resource registry. -/
@[expose] def roleAt (index : ℕ) : Option (Role × Bool) := do
  match ← WriteMixedFixedResources.indexAt index with
  | .initial ram => return (.source,ram)
  | .check ram => return (.check,ram)
  | .final ram => return (.target,ram)
  | _ => none

private theorem roleAtposition (role : Role) (ram : Bool) :
    roleAt (WriteMixedFixedResources.position (role.resource ram)) = some (role,ram) := by
  cases role <;> cases ram <;> decide

/-- A successful snapshot role selection identifies its original supervisor slot. -/
theorem positionOfRole {i : ℕ} {role : Role} {ram : Bool} (found : roleAt i = some (role,ram)) :
    WriteMixedFixedResources.position (role.resource ram) = i := by
  unfold roleAt at found
  cases h : WriteMixedFixedResources.indexAt i with
  | none => simp [h] at found
  | some id =>
    have pos := WriteMixedFixedResources.position_of_indexAt h
    cases id <;> simp [h] at found <;> obtain ⟨rfl,rfl⟩ := found <;> exact pos

variable (ctx : InstalledAssembly.Context)
attribute [local irreducible] WriteSourceRegistry.base

/-- All six fixed and checking clients retain their positions in the complete public
shard even after publication of the original Memory readbacks and public declarations. -/
theorem registered (role : Role) (ram : Bool) :
    let id := role.resource ram
    (NativeShard.assembly ctx).tables[WriteMixedFixedResources.position id]? =
      some (WriteMixedFixedResources.component ctx.image ctx.source ctx.target id) := by
  intro id
  let i := WriteMixedFixedResources.position id
  let final := ctx.rebasedHintQueue
  let base := WriteSourceRegistry.base ctx.image ctx.source ctx.target final
  let decorated := withSources ctx.image ctx.source ctx.target final
  have old := WriteMixedFixedResources.registered_at ctx.image ctx.source ctx.target final id
  change base.tables[i]? = _ at old
  have bound := (List.getElem?_eq_some_iff.mp old).1
  have size : i < decorated.tables.length := by
    rw [show decorated.tables = base.tables.mapIdx decorate from WriteSourceRegistry.tables_eq ..,List.length_mapIdx]
    exact bound
  have outside : sourceAt i = none := by cases role <;> cases ram <;> decide
  have layout : (NativeShard.assembly ctx).tables =
      (decorated.tables ++ WriteObservationAssembly.tables ctx.source ctx.target) ++
        [CommitmentDeclaration.source ctx.commitments] := rfl
  change (NativeShard.assembly ctx).tables[i]? = _
  rw [layout,List.getElem?_append_left (by rw [List.length_append]; omega),List.getElem?_append_left size,
    show decorated.tables = base.tables.mapIdx decorate from WriteSourceRegistry.tables_eq ..,List.getElem?_mapIdx,old]
  simp [decorate,outside]

attribute [local irreducible] NativeShard.assembly

variable {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime ctx.image ctx.source ctx.target events)
    {mixed : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime ctx.image) ctx.image.program AccessFrontier.initial ctx.source.realize events = some mixed)
    (data : ProverData SP1Field) (hint : ProverHint SP1Field) (keys : List ℕ)

/-- Build every client and provider from the same requested keys on the original event stream. -/
@[expose] noncomputable def table : Role → Bool → Table SP1Field
  | .source, ram => WriteMixedFixedResources.provider run routed data hint keys false ram
  | .check, ram => WriteMixedFixedResources.client run routed data hint keys true ram
  | .target, ram => WriteMixedFixedResources.provider run routed data hint keys true ram

theorem table_component (role : Role) (ram : Bool) :
    (table ctx run routed data hint keys role ram).component =
      WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram) := by cases role <;> cases ram <;> rfl

theorem table_valid (role : Role) (ram : Bool) :
    let actual := table ctx run routed data hint keys role ram
    actual.Constraints ∧ actual.Guarantees := by
  cases role with
  | check => exact MixedTargetMemory.fromExecution_valid run routed keys data hint ram
  | source =>
    have valid := WriteMixedFixedResources.funded run routed data hint keys false ram
    exact ⟨valid.1,valid.2.1⟩
  | target =>
    have valid := WriteMixedFixedResources.funded run routed data hint keys true ram
    exact ⟨valid.1,valid.2.1⟩

/-- Every target checker uses the same exact rounded height as the original finalizer
of the same type, even when long or repeated WRITEs observe untouched memory. -/
theorem check_height (ram : Bool) :
    let ts := terminals ctx.source.sail.memorySnapshot (MixedMemoryHistory.stream ctx.image ctx.source events mixed) keys data hint
    (table ctx run routed data hint keys .check ram).length = WitnessGeneration.demandHeight (ts.filter (fun r => r.ram == ram)).length :=
  MixedTargetMemory.checkTable_length _ _ _ _ _ _

private def select (family : Role → Bool → Table SP1Field) (i : ℕ) (old : Table SP1Field) : Table SP1Field :=
  (roleAt i).elim old (fun entry => family entry.1 entry.2)

/-- Install a registered family at the six fixed snapshot positions. Every table is rebound
to the same canonical data. -/
def installTables (family : Role → Bool → Table SP1Field)
    (layout : ∀ role ram, (family role ram).component = WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram))
    (w : EnsembleWitness (NativeShard.assembly ctx)) : EnsembleWitness (NativeShard.assembly ctx) :=
  EnsembleWitness.ofTables _ (w.tables.mapIdx (select family)) w.publicInput (by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map,List.getElem?_mapIdx,← w.tables_map_component,List.getElem?_map]
    cases atRow : w.tables[i]? with
    | none => rfl
    | some row =>
      simp only [Option.map_some,select]
      cases atRole : roleAt i with
      | none => rfl
      | some entry =>
        obtain ⟨role,ram⟩ := entry
        have eq := congrArg (fun cs : List (Component SP1Field) => cs[i]?) w.tables_map_component
        simp only [List.getElem?_map,atRow,Option.map_some] at eq
        have slot := registered ctx role ram
        dsimp only at slot
        rw [positionOfRole atRole,← eq] at slot
        exact congrArg some ((layout role ram).trans (Option.some.inj slot).symm))

/-- Regenerate the six snapshot slots from the selected keys of the released execution. -/
@[expose] noncomputable def install (w : EnsembleWitness (NativeShard.assembly ctx)) : EnsembleWitness (NativeShard.assembly ctx) :=
  installTables ctx (table ctx run routed data hint keys) (table_component ctx run routed data hint keys) w

theorem install_publicInput (w : EnsembleWitness (NativeShard.assembly ctx)) :
    (install ctx run routed data hint keys w).publicInput = w.publicInput := by simp only [install,installTables,EnsembleWitness.ofTables_publicInput]

/-- Regenerating the six snapshot clients preserves every ordered occurrence on channels
outside those six components. The other tables keep their original physical rows. -/
theorem install_other_ledger (w : EnsembleWitness (NativeShard.assembly ctx)) (ch : RawChannel SP1Field)
    (other : ∀ (role : Role) (ram : Bool), ch ∉ (WriteMixedFixedResources.component ctx.image ctx.source ctx.target (role.resource ram)).circuit.channels) :
    (install ctx run routed data hint keys w).interactionsWith ch = w.interactionsWith ch := by
  let updated := w.tables.mapIdx (select (table ctx run routed data hint keys))
  have same : updated.map (·.interactionsWith ch) = w.tables.map (·.interactionsWith ch) := by
    apply List.ext_getElem?
    intro i
    simp only [updated,List.getElem?_map,List.getElem?_mapIdx]
    cases atRow : w.tables[i]? with
    | none => rfl
    | some t =>
      simp only [Option.map_some]
      cases atRole : roleAt i with
      | none => simp only [select,atRole,Option.elim_none]
      | some pair =>
        obtain ⟨role,ram⟩ := pair
        have reg := registered ctx role ram
        dsimp only at reg
        rw [positionOfRole atRole,← w.tables_map_component,List.getElem?_map,atRow,Option.map_some] at reg
        simp only [select,atRole,Option.elim_some]
        have old := t.interactionsWith_nil_of_channel_not_mem ((Option.some.inj reg).symm ▸ other role ram)
        have next := (table ctx run routed data hint keys role ram).interactionsWith_nil_of_channel_not_mem
          ((table_component ctx run routed data hint keys role ram).symm ▸ other role ram)
        rw [old,next]
  let new := install ctx run routed data hint keys w
  have verifier : new.verifierInteractionsWith ch = w.verifierInteractionsWith ch := by
    apply Operations.interactionValuesWith_congr
    rfl
  change new.verifierInteractionsWith ch ++ new.tables.flatMap _ = w.verifierInteractionsWith ch ++ _
  rw [verifier]
  simp only [new,install,installTables,EnsembleWitness.ofTables_tables,withDerivedData_interactionsWith]
  exact congrArg (List.append _) (congrArg List.flatten same)

/-- All six regenerated clients and the retained prefix and suffix satisfy their assertions at final data. -/
theorem install_constraints (w : EnsembleWitness (NativeShard.assembly ctx))
    (free : LookupFree (NativeShard.assembly ctx).tables) (checked : w.Constraints) :
    (install ctx run routed data hint keys w).Constraints := by
  unfold install installTables
  apply EnsembleWitness.ofTables_constraints free
  intro t used
  obtain ⟨i,atSlot⟩ := List.getElem?_of_mem used
  rw [List.getElem?_mapIdx] at atSlot
  cases old : w.tables[i]? with
  | none => simp [old] at atSlot
  | some row =>
    rw [old,Option.map_some] at atSlot
    obtain rfl := Option.some.inj atSlot
    cases entry : roleAt i with
    | none => simpa only [select,entry,Option.elim_none] using checked row (List.mem_of_getElem? old)
    | some item => simpa only [select,entry,Option.elim_some] using (table_valid ctx run routed data hint keys item.1 item.2).1

/-- Canonical data rebinding preserves precisely the selected row arrays. -/
theorem install_arrays (w : EnsembleWitness (NativeShard.assembly ctx)) (role : Role) (ram : Bool) :
    let pos := WriteMixedFixedResources.position (role.resource ram)
    ((install ctx run routed data hint keys w).tables.map Table.table)[pos]? =
      some (table ctx run routed data hint keys role ram).table := by
  intro pos
  have bound := (List.getElem?_eq_some_iff.mp (registered ctx role ram)).1
  have inside : pos < w.tables.length := w.same_length ▸ bound
  simp only [install,installTables,EnsembleWitness.ofTables_tables,withDerivedData_map_table,
    List.getElem?_map,List.getElem?_mapIdx,List.getElem?_eq_getElem inside,Option.map_some,
    select,pos,roleAtposition,Option.elim_some]

/-- Every position outside the six endpoint roles retains its original physical array. -/
theorem install_other_arrays (w : EnsembleWitness (NativeShard.assembly ctx)) (i : ℕ) (other : roleAt i = none) :
    ((install ctx run routed data hint keys w).tables.map Table.table)[i]? = (w.tables.map Table.table)[i]? := by
  simp only [install,installTables,EnsembleWitness.ofTables_tables,withDerivedData_map_table,List.getElem?_map,List.getElem?_mapIdx]
  cases w.tables[i]? <;> simp only [Option.map_none,Option.map_some,select,other,Option.elim_none]

/-- Funding the six endpoint clients keeps the rows at every original Memory publisher. -/
theorem install_source_arrays (w : EnsembleWitness (NativeShard.assembly ctx)) (id : WriteProbe.AccessInventory.Source) :
    ((install ctx run routed data hint keys w).tables.map Table.table)[position id]? = (w.tables.map Table.table)[position id]? := by
  have other : roleAt (position id) = none := by
    cases id with
    | ordinary chip => cases chip <;> decide
    | host family => cases family with
      | ecall => decide
      | word last => cases last <;> decide
    | refresh => decide
    | finalizer ram => cases ram <;> decide
  exact install_other_arrays ctx run routed data hint keys w _ other

/-- Derived data preserve the generated height at each of the six selected positions. -/
theorem install_height (w : EnsembleWitness (NativeShard.assembly ctx)) (role : Role) (ram : Bool) :
    (install ctx run routed data hint keys w).heights[WriteMixedFixedResources.position (role.resource ram)]? =
      some (table ctx run routed data hint keys role ram).length := by
  have arrays := congrArg (Option.map List.length) (install_arrays ctx run routed data hint keys w role ram)
  simpa only [EnsembleWitness.heights,Table.length,List.getElem?_map,Option.map_map,Option.map_some,Function.comp_def] using arrays

end SP1Clean.Export.NativeShard.SnapshotClients
