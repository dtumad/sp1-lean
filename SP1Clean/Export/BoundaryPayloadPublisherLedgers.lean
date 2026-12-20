module

public import SP1Clean.Export.BoundaryPayloadPublisherInventory

/-! # Exact full ledgers of the thirteen original payload publishers

Projecting the physical order onto each source channel preserves the original
RAM family order and the HINT_READ/WRITE header order. No fresh site on either
channel is omitted from the physical height.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.NativeShard.SpatialReads.Payload
open Circuit Air.Flat BoundaryPayload
variable (ctx : InstalledAssembly.Context)

private def onlyRam : Publisher → Option RamSources.Family
  | .inl f => some f
  | .inr _ => none

private def onlyHost : Publisher → Option HostSources.Family
  | .inl _ => none
  | .inr f => some f

private theorem ram_order : physicalPublishers.filterMap onlyRam = ramFamilies := rfl
private theorem host_order : physicalPublishers.filterMap onlyHost = hostFamilies := rfl

attribute [local irreducible] HintPeaks.assembly marked

private theorem old_quiet (f : Publisher) (ch : RawChannel SP1Field) (fresh : ch ∈ channels) :
    ch ∉ (original ctx f).circuit.channels := fun used =>
  old_separate ctx ch ((prior ctx).tables_channels _ (List.mem_of_getElem? (original_at ctx f)) used) fresh

private theorem host_quiet (f : HostSources.Family) (w : EnsembleWitness (marked ctx)) :
    ((markedSource ctx (.inr f)).table w).interactionsWith ramChannel.toRaw = [] := by
  apply Table.interactionsWith_nil_of_channel_not_mem
  rw [(markedSource ctx (.inr f)).table_component]
  intro found
  rcases Receipt.channel_of_receipt (HostSources.original (HostResources.names ctx) f).circuit headerChannel (fun _ _ => trivial)
    (HostSources.projection (HostResources.names ctx) f) found with prior | equal
  · exact old_quiet ctx (.inr f) _ List.mem_cons_self prior
  · exact (by decide : "sp1.native.boundary_payload_ram" ≠ "sp1.native.boundary_payload_host") (congrArg RawChannel.name equal)

private theorem ram_quiet (f : RamSources.Family) (w : EnsembleWitness (marked ctx)) :
    ((markedSource ctx (.inl f)).table w).interactionsWith headerChannel.toRaw = [] := by
  apply Table.interactionsWith_nil_of_channel_not_mem
  rw [(markedSource ctx (.inl f)).table_component]
  intro found
  rcases Receipt.channel_of_receipt (RamSources.original f).circuit ramChannel (fun _ _ => trivial)
    (RamSources.projection f) found with prior | equal
  · exact old_quiet ctx (.inl f) _ (List.mem_cons_of_mem _ List.mem_cons_self) prior
  · exact (by decide : "sp1.native.boundary_payload_host" ≠ "sp1.native.boundary_payload_ram") (congrArg RawChannel.name equal)

/-- All original RAM source sites in the actual 125-table prefix. -/
theorem ram_published (w : EnsembleWitness (marked ctx)) : w.interactionsWith ramChannel.toRaw =
    (ramFamilies.flatMap (ramOccurrences ctx ((preserved ctx).transport w))).map (fun r => ramChannel.pushedIfValue r.1 r.2) := by
  rw [published_ledger ctx w _ List.mem_cons_self,← ram_order,List.filterMap_eq_flatMap_toList,List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr
  intro f _
  cases f with
  | inl f => simpa only [onlyRam,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using ram_source_ledger ctx w f
  | inr f => exact host_quiet ctx f w

/-- All physical headers, including each disabled row, beside their actual route and byte length. -/
theorem host_published (w : EnsembleWitness (marked ctx)) : w.interactionsWith headerChannel.toRaw =
    (hostFamilies.flatMap (hostOccurrences ctx ((preserved ctx).transport w))).map (fun r => headerChannel.pushedIfValue r.1 r.2) := by
  rw [published_ledger ctx w _ (List.mem_cons_of_mem _ List.mem_cons_self),← host_order,List.filterMap_eq_flatMap_toList,List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr
  intro f _
  cases f with
  | inl f => exact ram_quiet ctx f w
  | inr f => simpa only [onlyHost,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] using host_source_ledger ctx w f

end SP1Clean.Export.NativeShard.SpatialReads.Payload
