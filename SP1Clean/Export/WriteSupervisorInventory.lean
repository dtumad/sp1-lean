module

public import SP1Clean.Export.WriteByteProviderInstallation

/-! # Exhaustive typed inventory of the mixed supervisor after its six boundary tables

Memory publishers, host handlers, fixed resources and control tables cover all positions
outside the residual window of 23 Byte and Range tables. Each case identifies the actual
component and its physical index.
-/

public section

open Clean

namespace SP1Clean.Export.WriteSourceRegistry
open Circuit Air.Flat Semantics Soundness Machine WriteProbe.AccessInventory

/-- Prove a property of a physical position by its registered compiler family. -/
theorem supervisorCases {image : ProgramImage} {source target : ExecutionSnapshot} {finish : HostHintQueue.State SP1Field}
    {n : ℕ} {c : Component SP1Field} (inside : 6 ≤ n) (atSlot : (base image source target finish).tables[n]? = some c)
    (P : ℕ → Component SP1Field → Prop)
    (sources : ∀ id, P (position id) (original id))
    (hosts : ∀ id, P (WriteMixedHostTables.position id) (WriteMixedHostTables.component id))
    (fixed : ∀ id, P (WriteMixedFixedResources.position id) (WriteMixedFixedResources.component image source target id))
    (controls : ∀ id, P (WriteMixedControlTables.position id) (WriteMixedControlTables.component id))
    (bytes : ∀ i : Fin 23, P (32 + i.val) (ByteProviderDemand.component (WriteByteProviderInstallation.provider i))) : P n c := by
  have late := (List.getElem?_eq_some_iff.mp atSlot).1
  rw [base_length] at late
  cases src : sourceAt n with
  | some id =>
    have pos := position_of_sourceAt src
    have located := original_at image source target finish id
    rw [pos,atSlot] at located
    rw [← pos,Option.some.inj located]; exact sources id
  | none =>
    cases h : WriteMixedHostTables.indexAt n with
    | some id =>
      have located := WriteMixedHostTables.registered_at image source target finish id
      have pos := WriteMixedHostTables.position_of_indexAt h
      rw [pos,atSlot] at located
      rw [← pos,Option.some.inj located]; exact hosts id
    | none =>
      cases h' : WriteMixedFixedResources.indexAt n with
      | some id =>
        have pos := WriteMixedFixedResources.position_of_indexAt h'
        have located := WriteMixedFixedResources.registered_at image source target finish id
        rw [pos,atSlot] at located
        rw [← pos,Option.some.inj located]; exact fixed id
      | none =>
        cases h'' : WriteMixedControlTables.indexAt n with
        | some id =>
          have pos : WriteMixedControlTables.position id = n := eq_of_beq (List.find?_some (p := fun j => WriteMixedControlTables.position j == n) h'')
          have located := WriteMixedControlTables.registered_at image source target finish id
          rw [pos,atSlot] at located
          rw [← pos,Option.some.inj located]; exact controls id
        | none =>
          have mem : n ∈ (List.range' 6 (((base image source target finish).tables).drop 6).length).filter
              (fun j => (sourceAt j).isNone && (WriteMixedHostTables.indexAt j).isNone &&
                (WriteMixedFixedResources.indexAt j).isNone && (WriteMixedControlTables.indexAt j).isNone) := by
            apply List.mem_filter.mpr
            refine ⟨List.mem_range'_1.mpr ?_,by simp [src,h,h',h'']⟩
            rw [List.length_drop,base_length]; omega
          rw [WriteMixedControlTables.remaining_positions,List.mem_range'_1] at mem
          let slot : Fin 23 := ⟨n-32,by omega⟩
          have pos : 32 + slot.val = n := by dsimp [slot]; omega
          have located := WriteByteProviderInstallation.registered image source target finish slot
          rw [pos,atSlot] at located
          rw [← pos,Option.some.inj located]; exact bytes slot

end SP1Clean.Export.WriteSourceRegistry
