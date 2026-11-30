import SP1Clean.Export.NativeShardBoundary
import SP1Clean.Export.ProgramCounterCompilation
import SP1Clean.Export.WriteObservationBuild

/-! # The public shard with its independently authenticated event ceiling

Attach the scalar fetch budget to the actual ROM of the declaration and observation
assembly. The legacy endpoint-only verifier supplies the original 118 slots. The bounded
fetch total occupies the additional row in slot 118.
-/

namespace SP1Clean.Export.NativeShard
open Circuit Air.Flat Semantics Soundness FixedProgramProvider WriteObservationAssembly
private abbrev F := ZMod SP1Prime
local instance : Fact (2 < SP1Prime) := ⟨by decide⟩

variable (ctx : InstalledAssembly.Context)

/-- The complete WRITE observer slots follow the original registered providers. -/
theorem observer_tables : (observer ctx).tables =
    (WriteSourceRegistry.withSources ctx.image ctx.source ctx.target (SP1Clean.HostHintQueueBoundary.initial ctx.target.host.io.hints)).tables ++
      WriteObservationAssembly.tables ctx.source ctx.target := rfl

private theorem observer_preprocessing : (observer ctx).tables =
    (preprocessing ctx.image ctx.source ctx.target (SP1Clean.HostHintQueueBoundary.initial ctx.target.host.io.hints)).tables := rfl

attribute [local irreducible] WriteSourceRegistry.base WriteSourceRegistry.withSources WriteObservationAssembly.preprocessing
  WriteObservationAssembly.withCursors WriteObservationAssembly.assembly HostLocalCore.tables LocalCore.tables

private theorem rom_installed : (assembly ctx).tables[6]? = some (Preprocessed.component ctx.image) := by
  let final := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) ctx.target.host.io.hints
  let orig := Preprocessed.component (p := SP1Prime) ctx.image
  let prior := WriteSourceRegistry.base ctx.image ctx.source ctx.target final
  let supplied := WriteSourceRegistry.withSources ctx.image ctx.source ctx.target final
  have core : (LocalCore.tables (p := SP1Prime) ctx.image ctx.source)[6]? = some orig := by unfold LocalCore.tables; rfl
  have before : prior.tables[6]? = some orig :=
    (WriteSourceRegistry.retained_core_at ctx.image ctx.source ctx.target final 6 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans core
  have source : supplied.tables[6]? = some orig := by
    rw [show supplied.tables = prior.tables.mapIdx WriteSourceRegistry.decorate from WriteSourceRegistry.tables_eq ..]
    rw [List.getElem?_mapIdx,before,Option.map_some]
    rfl
  have inside : 6 < supplied.tables.length := (List.getElem?_eq_some_iff.mp source).1
  rw [tables_eq, observer_tables]
  change ((supplied.tables ++ WriteObservationAssembly.tables ctx.source ctx.target) ++ [_])[6]? = _
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),List.getElem?_append_left inside]
  exact source

/-- The original verifier-fixed Program ROM, at its authenticated physical position. -/
def programSlot : TableSlot (assembly ctx).tables (Preprocessed.component ctx.image) :=
  TableSlot.ofGetElem? (rom_installed ctx)

/-- The public installation that checks the actual field-encoded event count against the
independently chosen natural ceiling in the shard context. -/
def withEventCounter : Ensemble F SP1PublicIO :=
  ProgramCounterInstallation.assembly (assembly ctx) ctx.image (programSlot ctx) ctx.limits.events

/-- The accounting uses one physical counter table regardless of the ROM size or event limit. -/
theorem withEventCounter_table_count : (withEventCounter ctx).tables.length = 119 := by
  rw [withEventCounter,ProgramCounterInstallation.table_count,table_count]

theorem endpoint_lookup_free : LookupFree (assembly ctx).tables := by
  rw [tables_eq]
  apply LookupFree.append
  · rw [observer_preprocessing]
    exact WriteObservationAssembly.preprocessing_lookupFree
  apply LookupFree.cons _ LookupFree.nil
  rw [Component.lookups_eq]
  rfl

/-- The new public verifier retains every execution, header and declaration fact proved
by the original verifier. The projection preserves the exact original table occurrences. -/
theorem endpoint_of_event_statement {header : SP1PublicIO F} {heights : List ℕ}
    (accepted : (withEventCounter ctx).Statement .logUp header heights) :
    ∃ originalHeights, (assembly ctx).Statement .logUp header originalHeights :=
  ProgramCounterInstallation.project_statement _ _ _ (endpoint_lookup_free ctx) accepted

/-- Lift a funded native shard witness with admissible physical fetch usage to the
event-counted public statement at precisely its former heights followed by one. -/
theorem withEventCounter_compile (w : EnsembleWitness (assembly ctx)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : w.Balanced .logUp)
    (within : (ProgramCounterInstallation.weights _ _ (programSlot ctx) w).sum.val ≤ ctx.limits.events) :
    (withEventCounter ctx).Statement .logUp w.publicInput (w.heights ++ [1]) :=
  (ProgramCounterInstallation.compile_heights _ _ (programSlot ctx) w ctx.limits.events) ▸
    ProgramCounterInstallation.compile_statement _ _ (programSlot ctx) w _ (endpoint_lookup_free ctx) checked fit raw within

end SP1Clean.Export.NativeShard
