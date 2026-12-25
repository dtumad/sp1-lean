module

public import SP1Clean.Export.SpatialHintReadCapacity
public import SP1Clean.Export.MixedInstructionCapacity

/-! # Partition of the first 98 spatial Byte tables

Removing the 23 providers and the instruction, RAM and HINT_READ slots already reserved
leaves 43 original slots. The partition retains their individual padded rows even when
a registered table is Byte-silent.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads
open Circuit Air.Flat Semantics Soundness Machine WriteProbe.AccessInventory

variable {ctx : InstalledAssembly.Context}

/-- The 25 ordinary CPU tables followed by ECALL at their installed positions. -/
@[expose] def instructionTables (w : EnsembleWitness (withCumulativeResources ctx)) : List (Table SP1Field) :=
  WriteMixedSourceTables.instructionFetchers (fun id => originalTable ctx w (publisherIndex id))

/-- Complete Byte traffic on the 35 installed instruction, RAM and read tables. -/
@[expose] noncomputable def instructionAndReadByteSites (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) : ℕ :=
  ((sharedByteSlots ctx w).map (fun i => (w.tables[i.val].interactionsWith Channels.byteChannel.toRaw).length)).sum +
    ((hintReadTables w).flatMap (·.interactionsWith Channels.byteChannel.toRaw)).length +
    ((instructionTables w).flatMap (·.interactionsWith Channels.byteChannel.toRaw)).length +
    (((openingSlot ctx).table w).interactionsWith Channels.byteChannel.toRaw).length

/-- Actual slot of each of the sixteen commitment lanes. -/
@[expose] def bankIndex (d : Bool) (slot : Fin 8) : Fin 98 :=
  ⟨WriteMixedHostTables.position (.bank d (some slot)),by
    change 63 + ((if d then 11 else 3) + slot.val) < 98
    cases d <;> simp <;> omega⟩

/-- Residual slots with no Byte interactions, in physical order. -/
@[expose] def originalZeroByteSlots : List (Fin 98) :=
  [6,59,60,61,62,65,82,83,86,87,88,89,91,92,93,94,96,97]

/-- The original roles other than the provider bank and the already reserved 32 original clients. -/
@[expose] def originalResidualSlots : List (Fin 98) :=
  [0,2,3,5,55,56,57,64,90] ++ [false,true].flatMap (fun d => (List.finRange 8).map (bankIndex d)) ++
    originalZeroByteSlots

theorem residualSlot_outside {i : Fin 98} (used : i ∈ originalResidualSlots) : i.val < 32 ∨ 55 ≤ i.val := by
  have outside : ∀ j ∈ originalResidualSlots, j.val < 32 ∨ 55 ≤ j.val := by decide
  exact outside i used

/-- All physical occurrences on the residual original slots. -/
@[expose] noncomputable def originalResidualByteSites (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) : ℕ :=
  (originalResidualSlots.map fun i => ((originalTable ctx w i).interactionsWith Channels.byteChannel.toRaw).length).sum

private def window (start count : ℕ) (inside : start + count ≤ 98) : List (Fin 98) :=
  List.ofFn fun i : Fin count => ⟨start + i.val,by omega⟩

private def cpuSlots : List (Fin 98) :=
  InstructionChipId.all.map (fun id => publisherIndex (.ordinary id)) ++ [publisherIndex (.host .ecall)]

private theorem partition :
    (window 0 32 (by decide) ++ window 55 43 (by decide)).Perm
      ([1,4,95] ++ [63,84,85] ++ cpuSlots ++ originalResidualSlots) := by decide +kernel

private theorem window_tables (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx))
    (start count : ℕ) (inside : start + count ≤ 98) :
    (w.tables.drop start).take count = (window start count inside).map (originalTable ctx w) := by
  have size : w.tables.length = 123 := w.same_length.symm.trans (withCumulativeResources_count ctx)
  apply List.ext_getElem
  · simp [window,size]
    omega
  · intro i hi hj
    simp [window,originalTable,List.getElem_take,List.getElem_drop]

/-- The two physical index ranges outside the original provider bank are covered by the
instruction/read reservation and the disjoint residual slots. -/
theorem original_reader_sites_le (ctx : InstalledAssembly.Context) (w : EnsembleWitness (withCumulativeResources ctx)) :
    ((w.tables.take 32 ++ (w.tables.drop 55).take 43).flatMap (·.interactionsWith Channels.byteChannel.toRaw)).length ≤
      instructionAndReadByteSites ctx w + originalResidualByteSites ctx w := by
  let cost := fun i : Fin 98 => ((originalTable ctx w i).interactionsWith Channels.byteChannel.toRaw).length
  have windows := congrArg₂ (fun (x y : List (Table SP1Field)) => x ++ y) (window_tables ctx w 0 32 (by decide)) (window_tables ctx w 55 43 (by decide))
  rw [List.drop_zero,← List.map_append] at windows
  have same := (partition.map cost).sum_eq
  have cpu : ((instructionTables w).flatMap (·.interactionsWith Channels.byteChannel.toRaw)).length = (cpuSlots.map cost).sum := by
    simp only [instructionTables,WriteMixedSourceTables.instructionFetchers,cpuSlots,List.length_flatMap,List.map_append,List.map_map,
      Function.comp_def,cost,List.map_cons,List.map_nil]
  have hints : ((hintReadTables w).flatMap (·.interactionsWith Channels.byteChannel.toRaw)).length = ([63,84,85].map cost).sum := by
    simp only [hintReadTables,List.length_flatMap,cost,List.map_cons,List.map_nil]
  have shared : ([1,4,95].map cost).sum ≤
      ((sharedByteSlots ctx w).map (fun i => (w.tables[i.val].interactionsWith Channels.byteChannel.toRaw).length)).sum := by
    change cost 1 + (cost 4 + (cost 95 + 0)) ≤ cost 1 + (cost 4 + (cost 95 + (_ + (_ + 0))))
    omega
  rw [windows,List.length_flatMap,List.map_map]
  change ((window 0 32 _ ++ window 55 43 _).map cost).sum ≤ _
  rw [same]
  simp only [List.map_append,List.sum_append,instructionAndReadByteSites,cpu,hints]
  rw [opening_byte_ledger,List.length_nil,Nat.add_zero]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right shared _) _) _

end SP1Clean.Export.NativeShard.SpatialReads
