import SP1Clean.Export.SpatialByteFunding
import SP1Clean.Export.SpatialInstructionCapacity

/-! # Instruction and read capacity after replacing the Byte providers

Every instruction, HINT_READ, RAM and aligned WRITE slot in the reservation lies outside
the provider bank. Their complete Byte ledgers keep the same size after funding.
-/

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness Machine WriteProbe.AccessInventory
private abbrev F := ZMod SP1Prime
private abbrev byte := (Channels.byteChannel (p := SP1Prime)).toRaw
variable {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx))
  (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w))

private noncomputable abbrev atSlot (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 123) : List (Interaction F) :=
  (w.tables[i.val]'(by rw [← w.same_length,withCumulativeResources_count]; exact i.isLt)).interactionsWith byte

private theorem preserved (i : Fin 123) (outside : i.val < 32 ∨ 55 ≤ i.val) :
    atSlot (ByteFunding.replace ctx w typed) i = atSlot w i := by
  let next := ByteFunding.replace ctx w typed
  have inside (v : EnsembleWitness (withCumulativeResources ctx)) : i.val < v.tables.length := by
    rw [← v.same_length,withCumulativeResources_count]
    exact i.isLt
  have same := ByteFunding.slot_ledger ctx w typed i.val outside byte
  change (next.tables[i.val]?).map _ = _ at same
  rw [List.getElem?_eq_getElem (inside next),List.getElem?_eq_getElem (inside w),Option.map_some,Option.map_some] at same
  exact Option.some.inj same

/-- Funding the 23 Byte providers leaves the 35-table physical reservation exactly unchanged. -/
theorem instructionAndReadByteSites_after_funding :
    instructionAndReadByteSites ctx (ByteFunding.replace ctx w typed) = instructionAndReadByteSites ctx w := by
  let next := ByteFunding.replace ctx w typed
  have original (i : Fin 98) (outside : i.val < 32 ∨ 55 ≤ i.val) :
      (originalTable ctx next i).interactionsWith byte = (originalTable ctx w i).interactionsWith byte :=
    preserved w typed ⟨i.val,by omega⟩ outside
  have shared (v : EnsembleWitness (withCumulativeResources ctx)) :
      ((sharedByteSlots ctx v).map (fun i => (v.tables[i.val].interactionsWith byte).length)) =
        ([1,4,95,102,104] : List (Fin 123)).map (fun i => (atSlot v i).length) := rfl
  have sameShared : ([1,4,95,102,104] : List (Fin 123)).map (fun i => (atSlot next i).length) =
      ([1,4,95,102,104] : List (Fin 123)).map (fun i => (atSlot w i).length) := by
    apply List.map_congr_left
    intro i member
    apply congrArg List.length (preserved w typed i ?_)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  have hints : (hintReadTables next).flatMap (·.interactionsWith byte) = (hintReadTables w).flatMap (·.interactionsWith byte) := by
    simp only [hintReadTables,List.flatMap_cons,List.flatMap_nil,original 63 (by decide),original 84 (by decide),original 85 (by decide)]
  have cpu : (instructionTables next).flatMap (·.interactionsWith byte) = (instructionTables w).flatMap (·.interactionsWith byte) := by
    simp only [instructionTables,WriteMixedSourceTables.instructionFetchers,List.flatMap_append,List.flatMap_map,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply congrArg₂ List.append _ (original (publisherIndex (.host .ecall)) (by decide))
    apply List.flatMap_congr
    intro id member
    apply original
    left
    change 7 + InstructionChipId.all.idxOf id < 32
    have h : InstructionChipId.all.idxOf id < 25 := List.idxOf_lt_length_iff.mpr member
    omega
  change instructionAndReadByteSites ctx next = _
  simp only [instructionAndReadByteSites,shared,sameShared,hints,cpu,opening_byte_ledger]

end SP1Clean.Export.NativeShard.SpatialReads
