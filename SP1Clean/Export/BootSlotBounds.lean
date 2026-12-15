/-
Authors: Devon Tuma
-/
import SP1Clean.Export.BootTableRows
import SP1Clean.Export.BootSlots
import SP1Clean.Export.BootProviderCapacity

/-! # Public row budgets for the boot compiler

An allocation rule gives one physical position, a public height, and a bound on the
compiler output at that position. It counts every padded row independently of
the value of its interaction gates. Each rule uses the corresponding generator
or the installed fixed-column metadata.
-/

namespace SP1Clean.Export.BootExecution.SlotCapacity

open Circuit Air.Flat Semantics Machine FormalModel NativeShard NativeShard.SpatialReads

private abbrev Fp := ZMod SP1Prime
attribute [local irreducible] Payload.assembly HintPeaks.assembly SpatialReads.assembly OrderedGaps.assembly

variable {c : BootClaim} {w : OpenedWitness c} {hs : List Bytes}

/-- Bound the actual padded row count at one position of the installed registry. -/
def At (w : OpenedWitness c) (i n : Nat) : Prop :=
  ∀ h, w.rows.heights[i]? = some h → h ≤ n

/-- The position and allocation depend only on public data. -/
structure Rule where
  /-- Index in the complete physical assembly. -/
  position : Nat
  /-- The authorized physical height of this family, including padding. -/
  height : BootClaim → Nat
  /-- All compilable private suffixes fit, at every release-admissible public budget. -/
  covers : ∀ {c : BootClaim} {hs : List Bytes} {w : OpenedWitness c},
    c.limits.LE InstalledAssembly.fixedProviderPreset → compileOpened? c hs = some w →
      At w position (height c)

variable {i n : Nat}

/-- Translate a physical table-slot bound to the corresponding submitted height. -/
theorem ofSlot {component : Component Fp}
    (slot : TableSlot (Payload.assembly (context c w.hints (w.endpoint.snapshot c))).tables component)
    (index : slot.index.val = i) (bound : (slot.table w.rows).length ≤ n) : At w i n := by
  intro h found
  have inside : slot.index.val < w.rows.tables.length := by rw [← w.rows.same_length]; exact slot.index.isLt
  rw [← index,EnsembleWitness.heights,List.getElem?_map,List.getElem?_eq_getElem inside,Option.map_some] at found
  exact (Option.some.inj found).symm.trans_le bound

/-- Retained arrays have the height of the original generated rows. -/
theorem ofCells {rows : List (Array Fp)}
    (atSlot : (w.rows.tables.map Table.table)[i]? = some rows)
    (bound : rows.length ≤ n) : At w i n := by
  intro h found
  have same := congrArg (Option.map List.length) atSlot
  simp only [List.getElem?_map,Option.map_map,Option.map_some] at same
  rw [EnsembleWitness.heights,List.getElem?_map] at found
  exact (Option.some.inj (found.symm.trans same)).trans_le bound

/-- Use the exact fixed-column height of a preallocated component. -/
theorem ofFixed {component : Component Fp}
    (registered : (Payload.assembly (context c w.hints (w.endpoint.snapshot c))).tables[i]? = some component)
    (bound : ∀ rows, component.FixedRowsMatch rows → rows.length ≤ n) : At w i n := by
  let slot := TableSlot.ofGetElem? registered
  apply ofSlot slot (TableSlot.ofGetElem?_index _)
  have matchRows := (slot.table w.rows).fixed_rows_match
  rw [slot.table_component w.rows] at matchRows
  exact bound _ matchRows

/-- The 56 registered instruction, Byte/Range and control blocks use their generator bounds. -/
def family (f : BootTableRows.Family) : Rule where
  position := (BootTableRows.position f).val
  height c := BootTableRows.releaseCapacity c f
  covers := fun preset built =>
    ofSlot (BootTableRows.slot _ f) (BootTableRows.slot_position _ f)
      (BootTableRows.compiled_opening_fits preset built f)

end SP1Clean.Export.BootExecution.SlotCapacity
