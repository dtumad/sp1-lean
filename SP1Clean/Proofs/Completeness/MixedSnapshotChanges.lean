module

public import SP1Clean.Proofs.Completeness.MixedTargetMemory
public import SP1Clean.Semantics.Memory.MemoryFinalCheck

/-! # Exact changed locations in the mixed execution's terminal records

The tagged comparison covers all native RAM bytes, including RAM below the register
window. A location with different endpoint words has a real transfer, and the sorted
terminal inventory presents it exactly once. Restored words keep their terminal record
without contributing a change.
-/

public section

open Clean

namespace SP1Clean.TraceGen.MixedTargetMemory

open Circuit Air.Flat Semantics Soundness Machine FormalModel.Shard Channels
open WriteProbe.SparseBoundary

variable {image : ProgramImage} {source target : ExecutionSnapshot} {events : List ExecutionEvent}
    (run : AdmissibleExecution (.native SP1Prime) SP1Prime image source target events) {rows : List MixedCompiledRow}
    (routed : routeMixedRows? (policy SP1Prime image) image.program AccessFrontier.initial source.realize events = some rows)

include run routed

/-- Every verifier-demanded change was genuinely touched. The finite comparison also
checks low RAM, where the untagged bus address alone would be ambiguous. -/
theorem changed_touched :
    source.sail.memorySnapshot.changes target.sail.memorySnapshot ⊆
      touchedMemoryLocations (MixedMemoryHistory.stream image source events rows) := by
  obtain ⟨_,_,transfers,_⟩ := MixedMemoryHistory.records run routed
  intro loc changed
  obtain ⟨bound,different⟩ := (MemorySnapshot.mem_changes_iff _ _ loc).mp changed
  by_contra absent
  have equal := transfers.untouched_word absent
  have incoming := run.1.1.memory.locContent_of_address_lt loc bound
  have outgoing := (target.sail.memorySnapshot_realizes (fun reg => run.1.frame.1.init reg)).locContent_of_address_lt loc bound
  exact different (Option.some.inj (incoming.symm.trans (equal.trans outgoing)))

/-- Filtering the actual terminals by the finite endpoint comparison contributes exactly
one copy of each changed location, for any extra sparse observer requests. -/
theorem selected_changes (keys : List ℕ) (data : ProverData SP1Field) (hint : ProverHint SP1Field) :
    let stream := MixedMemoryHistory.stream image source events rows
    let ts := terminals source.sail.memorySnapshot stream keys data hint
    let changes := source.sail.memorySnapshot.changes target.sail.memorySnapshot
    ((ts.map (fun r => MemoryMsg.locOf r.record)).filter (fun loc => decide (loc ∈ changes))).Perm changes := by
  intro stream ts changes
  let loc (r : Terminal SP1Field) := MemoryMsg.locOf r.record
  have layout := MixedMemoryHistory.addresses_in_layout run routed
  have valid := terminals_valid source.sail.memorySnapshot stream keys layout data hint
  have address (r : Terminal SP1Field) (used : r ∈ ts) : (loc r).busAddress = r.key :=
    (valid r used).canonical.2.2.symm.trans (valid r used).1
  have unique : (ts.map loc).Nodup := by
    apply List.Nodup.of_map MemLoc.busAddress
    rw [List.map_map,show ts.map (MemLoc.busAddress ∘ loc) = ts.map Terminal.key from List.map_congr_left (fun r hr => address r hr)]
    exact (List.pairwise_map.mpr (terminals_ordered _ _ keys layout.canonical data hint)).sortedLT.nodup
  apply (List.perm_ext_iff_of_nodup (unique.filter _) (MemorySnapshot.changes_nodup _ _)).mpr
  intro l
  rw [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun changed => ⟨?_,changed⟩⟩
  have touched := changed_touched run routed changed
  have used : l.busAddress ∈ (memoryInitialEntries stream).map MemRecordEntry.addr := by
    rw [memoryInitialEntries_addresses]
    exact List.mem_map_of_mem touched
  have scheduled : l.busAddress ∈ ts.map Terminal.key := by
    rw [show ts.map Terminal.key = _ from terminals_keys _ _ keys layout.canonical data hint]
    exact mem_keys.mpr (Or.inl used)
  obtain ⟨r,hr,atKey⟩ := List.mem_map.mp scheduled
  exact List.mem_map.mpr ⟨r,hr,MemLoc.busAddress_injective_of_canonical (valid r hr).canonical.1
    (canonical_of_mem_touched layout.canonical touched) ((address r hr).trans atKey)⟩

end SP1Clean.TraceGen.MixedTargetMemory
