module

public import SP1Clean.Export.SpatialByteFunding
public import SP1Clean.Export.SpatialInstructionCapacity

/-! # Instruction and read capacity after replacing the Byte providers

Every instruction, HINT_READ, RAM and aligned WRITE slot in the reservation lies outside
the provider bank. Their complete Byte ledgers keep the same size after funding.
-/

public section

open Clean

namespace SP1Clean.Export.NativeShard.SpatialReads

open Circuit Air.Flat Semantics Soundness Machine WriteProbe.AccessInventory
variable {ctx : InstalledAssembly.Context} (w : EnsembleWitness (withCumulativeResources ctx))
  (typed : WriteByteConsumers.Reads (ByteFunding.readers ctx w))

private noncomputable abbrev atSlot (w : EnsembleWitness (withCumulativeResources ctx)) (i : Fin 123) : List (Interaction SP1Field) :=
  (w.tables[i.val]'(by rw [← w.same_length,withCumulativeResources_count]; exact i.isLt)).interactionsWith Channels.byteChannel.toRaw

private theorem preserved (i : Fin 123) (outside : i.val < 32 ∨ 55 ≤ i.val) :
    atSlot (ByteFunding.replace ctx w typed) i = atSlot w i := by
  have atIndex (v : EnsembleWitness (withCumulativeResources ctx)) :
      (v.tables[i.val]?).map (·.interactionsWith Channels.byteChannel.toRaw) = some (atSlot v i) := by
    rw [List.getElem?_eq_getElem (by rw [← v.same_length,withCumulativeResources_count]; exact i.isLt)]
    rfl
  have same := ByteFunding.slot_ledger ctx w typed i.val outside Channels.byteChannel.toRaw
  exact Option.some.inj ((atIndex _).symm.trans (same.trans (atIndex _)))

private theorem reservation_congr (next : EnsembleWitness (withCumulativeResources ctx))
    (same : ∀ i : Fin 123, i.val < 32 ∨ 55 ≤ i.val → atSlot next i = atSlot w i) :
    instructionAndReadByteSites ctx next = instructionAndReadByteSites ctx w := by
  have original (i : Fin 98) (outside : i.val < 32 ∨ 55 ≤ i.val) :
      (originalTable ctx next i).interactionsWith Channels.byteChannel.toRaw = (originalTable ctx w i).interactionsWith Channels.byteChannel.toRaw :=
    same ⟨i.val,by omega⟩ outside
  have shared (v : EnsembleWitness (withCumulativeResources ctx)) :
      ((sharedByteSlots ctx v).map (fun i => (v.tables[i.val].interactionsWith Channels.byteChannel.toRaw).length)) =
        ([1,4,95,102,104] : List (Fin 123)).map (fun i => (atSlot v i).length) := rfl
  have sameShared : ([1,4,95,102,104] : List (Fin 123)).map (fun i => (atSlot next i).length) =
      ([1,4,95,102,104] : List (Fin 123)).map (fun i => (atSlot w i).length) := by
    apply List.map_congr_left
    intro i member
    apply congrArg List.length (same i ?_)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide
  have hints : (hintReadTables next).flatMap (·.interactionsWith Channels.byteChannel.toRaw) = (hintReadTables w).flatMap (·.interactionsWith Channels.byteChannel.toRaw) := by
    simp only [hintReadTables,List.flatMap_cons,List.flatMap_nil,original 63 (by decide),original 84 (by decide),original 85 (by decide)]
  have cpu : (instructionTables next).flatMap (·.interactionsWith Channels.byteChannel.toRaw) = (instructionTables w).flatMap (·.interactionsWith Channels.byteChannel.toRaw) := by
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
  unfold instructionAndReadByteSites
  rw [shared,shared,sameShared,hints,cpu,opening_byte_ledger,opening_byte_ledger]

/-- Funding the 23 Byte providers leaves the 35-table physical reservation exactly unchanged. -/
theorem instructionAndReadByteSites_after_funding :
    instructionAndReadByteSites ctx (ByteFunding.replace ctx w typed) = instructionAndReadByteSites ctx w := by
  exact reservation_congr w _ (preserved w typed)

end SP1Clean.Export.NativeShard.SpatialReads
