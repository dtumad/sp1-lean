/-
Authors: Devon Tuma
-/
import SP1Clean.Export.BootSlotBounds

/-! # Boot providers at their physical public capacities

Program and source-memory heights come from the public image. The outgoing
RAM bank and the two private hint providers use the release payload ceiling.
-/

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel FormalModel.Shard TraceGen
open NativeShard NativeShard.SpatialReads WitnessGeneration

attribute [local irreducible] Payload.assembly SpatialReads.assembly OrderedGaps.assembly

variable (ctx : InstalledAssembly.Context)

/-- Payload publishing leaves these positions unchanged. -/
theorem priorAt {i : Nat} (small : i < 125) (other : Payload.atPosition i = none) :
    (Payload.assembly ctx).tables[i]? = (Payload.prior ctx).tables[i]? := by
  rw [Payload.decorated_at ctx small, List.getElem?_eq_getElem (by rw [HintPeaks.table_count]; exact small),
    Option.map_some]
  simp only [Payload.decorate, other, Option.elim_none]

/-- All non-decorated spatial components survive both resource passes. -/
theorem spatialAt {i : Nat} (small : i < 120) (other : Payload.atPosition i = none)
    (unchanged : i ≠ 6 ∧ i ≠ 63 ∧ i ≠ 106 ∧ i ≠ 109 ∧ i ≠ 114) :
    (Payload.assembly ctx).tables[i]? = (SpatialReads.assembly ctx).tables[i]? := by
  rw [priorAt ctx (by omega) other, HintPeaks.retains_host ctx (by omega) (by omega) (by omega),
    HostResources.retains_spatial ctx small (by omega) (by omega) (by omega)]

private theorem programAt :
    (Payload.assembly ctx).tables[6]? =
      some (FixedProgramProvider.EventCount.component (ProgramCounterInstallation.name (SpatialReads.assembly ctx)) ctx.image) := by
  rw [priorAt ctx (by decide) rfl, Payload.retains ctx (by decide),
    HostResources.retains_event ctx (by decide) (by decide) (by decide)]
  let slot := SpatialReads.programSlot ctx
  let rom := ProgramCounterInstallation.recordedSlot (SpatialReads.assembly ctx) ctx.image slot
  let layout := ProgramCounterInstallation.appended (SpatialReads.assembly ctx) ctx.image slot ctx.limits.events
  exact (layout.prefixSlot rom).lookup

/-- The event counter preserves the preprocessed ROM height. -/
def program : Rule where
  position := WriteMixedFixedResources.position .program
  height c := FixedProgramProvider.Preprocessed.height (p := SP1Prime) c.image
  covers := by
    intro c hs w _ _
    apply ofFixed (programAt _)
    intro rows fixed
    exact fixed.1.le

/-- Public boot register inventory and the byte-interval inventory of the loaded image. -/
def initial (ram : Bool) : Rule where
  position := WriteMixedFixedResources.position (.initial ram)
  height c := if ram then
    (InitialMemoryLookup.membership (p := SP1Prime) c.image.memorySnapshot.memory (2^48) "sp1.native.initial_memory").height
    else 32
  covers := by
    intro c hs w _ _
    apply ofFixed (Payload.fixed_provider_at _ (.initial ram) (by simp))
    intro rows fixed
    cases ram
    · refine fixed.1.trans_le ?_
      change 2 ^ Nat.clog 2 ((c.boot w.hints).sail.memorySnapshot.registerTable (p := SP1Prime)).length ≤ 32
      rw [MemorySnapshot.registerTable_length]
      decide
    · exact fixed.1.le

/-- The public program determines its own table of byte write permissions. -/
def permissions : Rule where
  position := WriteMixedFixedResources.position (.permission true)
  height c := (c.image.writePermissionTable (p := SP1Prime)).height
  covers := by
    intro c hs w _ _
    apply ofFixed (Payload.fixed_provider_at _ (.permission true) (by decide))
    intro rows fixed
    exact fixed.1.le

/-- The outgoing registers occupy 32 rows. Each live RAM byte contributes at most
two boundaries to the table of constant intervals. -/
def target (ram : Bool) : Rule where
  position := WriteMixedFixedResources.position (.final ram)
  height c := if ram then (BootProviders.releaseCapacity c).ports else 32
  covers := by
    intro c hs w _ built
    let t := w.native.target
    let slot := targetMemorySlot (context c w.hints t) ram
    apply ofSlot slot rfl
    have shape := (slot.table w.rows).fixed_rows_match
    rw [slot.table_component w.rows] at shape
    cases ram
    · refine shape.1.trans_le ?_
      change 2 ^ Nat.clog 2 (t.sail.memorySnapshot.registerTable (p := SP1Prime)).length ≤ 32
      rw [MemorySnapshot.registerTable_length]
      decide
    · have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1.1.1
      have support := run.endpoint_support (endpoint := t) (by simp [t])
      change (t.sail.memory.supportBelow (2^48)).card + 125 ≤ c.limits.boundaryBytes at support
      refine shape.1.trans_le ?_
      change (InitialMemoryLookup.membership (p := SP1Prime) t.sail.memory (2^48) "sp1.native.target_memory").height ≤ _
      rw [InitialMemoryLookup.membership_height]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      apply Nat.clog_mono_right
      exact (t.sail.memory.intervals_length_le (2^48)).trans (by
        change 2 * _ + 1 ≤ 2 * (c.limits.boundaryBytes - 125) + 1
        omega)

/-- The source payload pays for every initial node and every padded hint word. -/
def hint (word : Bool) : Rule where
  position := WriteMixedFixedResources.position (.hint word)
  height := BootProviders.releaseHintWords
  covers := by
    intro c hs w preset built
    let ctx := context c w.hints w.native.target
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1.1.1
    have small : c.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
    have bound := run.fixed_hint_capacity (small.trans (by decide))
    cases word
    · apply ofSlot (hintNodeSlot ctx) rfl
      have fixed := ((hintNodeSlot ctx).table w.rows).fixed_rows_match
      rw [(hintNodeSlot ctx).table_component w.rows] at fixed
      exact fixed.1.trans_le bound.2.2.2.1
    · apply ofSlot (hintSourceSlot ctx) rfl
      have fixed := ((hintSourceSlot ctx).table w.rows).fixed_rows_match
      rw [(hintSourceSlot ctx).table_component w.rows] at fixed
      exact fixed.1.trans_le bound.2.2.2.2.1

/-- A suffix table has an extra row for the empty root, followed by power-of-two padding. -/
def suffix : Rule where
  position := 123
  height c := 2 * (min c.limits.liveHints (BootProviders.releaseHintWords c) + 1)
  covers := by
    intro c hs w preset built
    let slot := hintSuffixSlot (context c w.hints w.native.target)
    apply ofSlot slot rfl
    have fixed := (slot.table w.rows).fixed_rows_match
    rw [slot.table_component w.rows] at fixed
    have run := (w.native.execution_of_check (compileOpened?_accepted built).2).1.1.1
    have fit : (c.publicInputs.hints ++ w.hints).length ≤ c.limits.liveHints := run.boundaryBounds.1 .liveHints
    have small : c.limits.boundaryBytes ≤ 2^29 + 124 := preset.2.2.2.2.2.2.2.2.2.1
    have cap := run.fixed_hint_capacity (small.trans (by decide))
    have words : (c.publicInputs.hints ++ w.hints).length ≤ BootProviders.releaseHintWords c :=
      cap.1.symm.trans_le ((StaticTable.length_le_height _).trans cap.2.2.2.1)
    exact fixed.1.trans_le ((HintNodeOccupancy.source_height_bound (p := SP1Prime) (c.publicInputs.hints ++ w.hints)).1.le.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_min fit words) 1)))

end SP1Clean.Export.BootExecution.SlotCapacity
