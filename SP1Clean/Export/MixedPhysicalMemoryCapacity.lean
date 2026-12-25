module

public import SP1Clean.Export.MixedPhysicalMemoryBoundary
import SP1Clean.Export.WritePointSourceCapacity
import SP1Clean.Proofs.Chips.SyscallInstrsChip.Ledger
import SP1Clean.Proofs.Completeness.WriteCountedCost
public import SP1Clean.Proofs.Completeness.WriteQuietGap

/-! # Complete physical occurrence count for SP1Memory

Every interior transfer contributes one pull and one push per original readback site.
The sparse source and finalizer of each bank have the same physical height. The
checkpoint contributes at most six more sites, all within the installed prime field.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.MixedPhysicalMemory
open Circuit Air.Flat Channels Semantics Soundness Machine TraceGen FormalModel.Shard
open WriteProbe WriteProbe.SparseBoundary WriteProbe.AccessInventory

/-- Use the input encoding of the instruction selected by the physical inventory. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Inputs :=
  (supportedChipFor (p := SP1Prime) id).kind.provableInputs

/-- Use the column encoding of the instruction selected by the physical inventory. -/
local instance (id : InstructionChipId) : ProvableType (supportedChipFor (p := SP1Prime) id).kind.Cols :=
  (supportedChipFor (p := SP1Prime) id).kind.provableCols

private theorem evaluated_width (c : Component SP1Field) (env : Environment SP1Field) :
    c.channelWidth memoryChannel.toRaw = (c.operations.interactionValuesWith memoryChannel.toRaw env).length := (List.length_map ..).symm

private theorem width (id : Source) (atId : id ∈ interior) : (original (p := SP1Prime) id).channelWidth memoryChannel.toRaw = 2 * perRow (p := SP1Prime) id := by
  let env := Environment.fromArray (#[] : Array SP1Field) (.empty SP1Field)
  cases id with
  | finalizer _ => simp [interior] at atId
  | ordinary id =>
    change ((ProtectedOrdinaryReceipt.component id).operations.interactionsWith memoryChannel.toRaw).length = _
    rw [ProtectedOrdinaryReceipt.interactions id _ (ne_of_apply_ne RawChannel.name (by decide)),ProtectedOrdinaryReceipt.provider_interactions id _
      (ne_of_apply_ne RawChannel.name (by decide)),Component.interactionsWith_eq]
    change ((((supportedChipFor (p := SP1Prime) id).circuit.main (varFromOffset (supportedChipFor (p := SP1Prime) id).kind.Inputs 0)).operations _).interactionsWith memoryChannel.toRaw).length = _
    rw [OrdinarySources.original_memory,List.length_map]
    cases id <;> rfl
  | host family => cases family with
    | word last =>
      rw [evaluated_width _ env]
      change ((HintReadCoverage.view last).component.operations.interactionValuesWith memoryChannel.toRaw env).length = _
      rw [HintReadWriteLedger.row_memory_values (last,env)]
      rfl
    | ecall =>
      change (HostCallLedger.producer.operations.interactionsWith memoryChannel.toRaw).length = _
      rw [← HostCallProjection.other_interactions memoryChannel.toRaw (ne_of_apply_ne RawChannel.name (by decide)),Component.interactionsWith_eq]
      change (((SyscallInstrsChip.main (varFromOffset SyscallInstrsChip.Inputs 0 : Var SyscallInstrsChip.Inputs SP1Field)).operations (size SyscallInstrsChip.Inputs)).interactionsWith memoryChannel.toRaw).length = _
      rw [SyscallInstrsChip.Ledger.syscallInstrsInteractionsWith_memory]
      rfl
  | refresh =>
    rw [Component.channelWidth,Component.interactionsWith_eq]
    change (((MemoryBumpChip.main (varFromOffset MemoryBumpChip.Inputs 0 : Var MemoryBumpChip.Inputs SP1Field)).operations (size MemoryBumpChip.Inputs)).interactionsWith memoryChannel.toRaw).length = _
    rw [memoryBumpMain_memoryInteractions]
    rfl

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : ReleaseAdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)
    (needed : Bool) (data : ProverData SP1Field) (hint : ProverHint SP1Field)

/-- The complete site ceiling includes the zero-weight checkpoint, every padded transfer
bucket, and both matching source/finalizer banks, at the existing native resource limits. -/
theorem capacity : (ledger run routed (registerRequests needed) data hint).length ≤ 1_958_740_038 := by
  let keys := registerRequests needed
  let tables := WriteMixedSourceTables.sourcesForKeys run routed data hint keys
  let n (id : Source) := (tables id).length * perRow (p := SP1Prime) id
  let tape := MixedMemoryHistory.stream image source events rows
  let s := source.sail.memorySnapshot
  let init := initial run routed keys data hint
  let env := Environment.fromArray (#[] : Array SP1Field) (.empty SP1Field)
  have pair (ram : Bool) : ((init ram).interactionsWith memoryChannel.toRaw ++ (tables (.finalizer ram)).interactionsWith memoryChannel.toRaw).length = 2 * n (.finalizer ram) := by
    let final := tables (.finalizer ram)
    have same : (init ram).length = final.length :=
      (compiled_boundaries_valid s tape keys (MixedMemoryHistory.addresses_in_layout run.1 routed) data hint ram).2.2.2.2
    have a : (init ram).component.channelWidth memoryChannel.toRaw = 1 := by
      rw [evaluated_width _ env]
      rw [show (init ram).component = SparseBoundary.source s ram by cases ram <;> rfl]
      change ((SparseBoundary.source s ram).operations.interactionValuesWith memoryChannel.toRaw env).length = 1
      rw [source_ledger s ram env]
      rfl
    have b : final.component.channelWidth memoryChannel.toRaw = 1 := by
      rw [evaluated_width _ env]
      change ((originalFinal ram).operations.interactionValuesWith memoryChannel.toRaw env).length = 1
      rw [original_final_memory_values ram env]
      rfl
    rw [List.length_append,Table.interactionsWith_length,Table.interactionsWith_length,a,b,same]
    change final.length * 1 + final.length * 1 = 2 * (final.length * 1)
    omega
  have middle : (interior.flatMap (fun id => (tables id).interactionsWith memoryChannel.toRaw)).length = 2 * (interior.map n).sum := by
    rw [List.length_flatMap]
    calc
      _ = (interior.map fun id => 2 * n id).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro id member
        rw [Table.interactionsWith_length, show (tables id).component = original id from WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys id, width id member]
        unfold n
        ac_rfl
      _ = _ := by rw [List.sum_map_mul_left]
  have perm : ([Source.finalizer false,Source.finalizer true] ++ interior).Perm sources := by
    let instructions := InstructionChipId.all.map Source.ordinary
    let hosts : List Source := [.host .ecall,.host (.word false),.host (.word true)]
    let ends : List Source := [.finalizer false,.finalizer true]
    have move := (List.perm_append_comm (l₁ := ends) (l₂ := interior)).trans (List.Perm.append_right ends
        (show interior.Perm ((instructions ++ hosts) ++ [.refresh]) by
          simpa only [interior,instructions,hosts,List.append_assoc,List.cons_append,List.nil_append]
            using List.perm_append_comm (l₁ := [Source.refresh]) (l₂ := instructions ++ hosts)))
    simpa only [sources,instructions,hosts,ends,List.append_assoc,List.cons_append,List.nil_append] using move
  have total := (perm.map n).sum_eq
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at total
  have certificate := (WriteMixedSourceTables.point_source_capacity run routed needed data hint).1
  rw [AccessInventory.records_length _ (WriteMixedSourceTables.sourcesForKeys_registered run routed data hint keys)] at certificate
  change (sources.map n).sum ≤ _ at certificate
  have legacy := (checkpoint source target data).2
  unfold ledger
  rw [List.length_append,List.length_append,pair false,pair true,List.length_append,middle]
  omega

end SP1Clean.Export.MixedPhysicalMemory
