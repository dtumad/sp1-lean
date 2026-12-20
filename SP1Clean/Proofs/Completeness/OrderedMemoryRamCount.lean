module

public import SP1Clean.Proofs.Completeness.OrderedMemoryGapCapacity

/-! # Exact RAM cardinality of the original ordered snapshot inventory

Every distinct touched RAM cell contributes its aligned byte address once. A WRITE
can add x12 to the register side only, regardless of the size of its observed buffer.
-/

public section

open Clean

namespace SP1Clean.WriteProbe.SparseBoundary

open Air.Flat Circuit Semantics TraceGen

/-- The physical RAM terminals are in one-to-one correspondence with the distinct
originally accessed RAM cells, independently of the WRITE length-register request. -/
theorem ram_count_eq (s : MemorySnapshot) (stream : List MemoryHistoryAccess) (need : Bool)
    (layout : MemoryAddressesInLayout stream) (data : ProverData (ZMod SP1Prime)) (hint : ProverHint (ZMod SP1Prime)) :
    ((terminals s stream (registerRequests need) data hint).filter (fun r => r.ram == true)).length =
      (QuietWordIntervals.touchedCells stream).card := by
  let rows := terminals s stream (registerRequests need) data hint
  let ram := rows.filter (fun r => r.ram == true)
  let addresses := (ram.map Terminal.key).toFinset
  let cells := QuietWordIntervals.touchedCells stream
  have valid := terminals_valid s stream (registerRequests need) layout data hint
  have ordered := terminals_ordered s stream (registerRequests need) layout.canonical data hint
  have unique : (ram.map Terminal.key).SortedLT := (List.pairwise_map.mpr (ordered.filter _)).sortedLT
  have located := terminals_keys s stream (registerRequests need) layout.canonical data hint
  rw [memoryInitialEntries_addresses] at located
  have image : addresses = cells.image (fun c => c * 8) := by
    ext k
    constructor
    · intro hk
      obtain ⟨r,selected,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
      have hr := List.mem_filter.mp selected
      have lower := ((valid r hr.1).ram_key (by simpa using hr.2)).1
      have used := List.mem_map_of_mem (f := Terminal.key) hr.1
      change r.key ∈ rows.map Terminal.key at used
      rw [show rows.map Terminal.key = _ from located,mem_keys] at used
      rcases used with physical | ⟨extra,_⟩
      · obtain ⟨loc,inside,eq⟩ := List.mem_map.mp physical
        cases loc with
        | reg j =>
          change j.toNat = r.key at eq
          have bounded := j.isLt
          omega
        | ram c => exact Finset.mem_image.mpr ⟨c.toNat,(QuietWordIntervals.mem_touchedCells stream c).mpr inside,eq⟩
      · cases need <;> simp [registerRequests] at extra
        omega
    · intro hk
      obtain ⟨n,inCells,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨loc,physical,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp inCells)
      cases loc with
      | reg j => cases eq
      | ram c =>
        obtain rfl := Option.some.inj eq
        obtain ⟨a,ha,atLoc⟩ := mem_touchedMemoryLocations.mp physical
        have lo := (layout a ha c atLoc).1
        have found : c.toNat * 8 ∈ rows.map Terminal.key := by
          rw [show rows.map Terminal.key = _ from located,mem_keys]
          exact Or.inl (List.mem_map.mpr ⟨.ram c,physical,rfl⟩)
        obtain ⟨r,hr,key⟩ := List.mem_map.mp found
        have tag : r.ram = true := by
          cases h : r.ram with
          | false =>
            have small := (valid r hr).register_key h
            change 2^16 ≤ c.toNat * 8 at lo
            omega
          | true => rfl
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [tag]⟩,key⟩)
  have cards := congrArg Finset.card image
  simpa only [addresses,List.toFinset_card_of_nodup unique.nodup,List.length_map,
    Finset.card_image_of_injective _ (show Function.Injective (fun c : ℕ => c * 8) by intro a b h; change a * 8 = b * 8 at h; omega)] using cards

end SP1Clean.WriteProbe.SparseBoundary
