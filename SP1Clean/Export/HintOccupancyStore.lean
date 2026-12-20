module

public import SP1Clean.Export.WriteReturnedBuffers
public import SP1Clean.Proofs.Operations.HintOccupancySoundness
public import SP1Clean.Export.WriteAllocationFrontier

/-! # Live hint bounds on the native observer's exact persistent store

The mandatory node-ticket permutation ranges over every genuine allocating row. Its
last physical word recovers the unpadded natural length, even when there are no later
readers. The contiguous allocation frontier supplies coverage of every fresh root.
-/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Semantics.HintQueue Soundness HintNodeOccupancy
variable {image : ProgramImage} {source target : ExecutionSnapshot}

private theorem occupancy_stored (w : EnsembleWitness (native image source target)) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store} (stored : PersistentQueue w store)
    (r : HintNodeOccupancy.Step SP1Field) (n : WriteAllocation.Step SP1Field) (member : n ∈ (allocationInputs (observed w)).2)
    (same : n.node.node = r.node) : r.Stored store := by
  obtain ⟨path,walk,physical⟩ := node_word_walk w ok fit raw n member
  have checks (v) (m : v ∈ path) := (native_word_endpoints w ok fit raw).2 v (physical v m)
  obtain ⟨_,last,mem,owner,_,ends⟩ := WriteAllocation.Words.walk_inventory n.contents path walk checks
  obtain ⟨node,atNode,tail,_⟩ := stored.nodes n member
  have length := WriteAllocation.stored_length ((allocation_endpoints w ok fit raw).2 n member)
    (stored.nodes n member) (checks last mem) (stored.words last (physical _ mem)) owner ends atNode
  refine ⟨n,node.bytes,same,?_,length.symm⟩
  rw [← same,atNode,tail]

/-- The checked suffix recurrence and the two physical message matches imply both live
ceilings for the full persistent store of an accepting native witness. -/
theorem physical_store_peaks (w : EnsembleWitness (native image source target)) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) {store : Store} (stored : PersistentQueue w store)
    (limits : ResourceLimits) (input : QueueFits limits source.host.io.hints) (rows : List (HintNodeOccupancy.Step SP1Field))
    (localCheck : ∀ r ∈ rows, r.parent.Bounded → r.Valid limits)
    (tickets : ((allocationInputs (observed w)).2.map (·.node.node)).Perm (rows.map (·.node)))
    (parents : ∀ r ∈ rows,(HintNodeOccupancy.sourceTable source.host.io.hints).Spec r.parent ∨ ∃ q ∈ rows,q.child = r.parent) :
    checkOccupancies limits store = true := by
  have actual (r) (mem : r ∈ rows) : r.Stored store := by
    have node := tickets.mem_iff.mpr (List.mem_map_of_mem (f := HintNodeOccupancy.Step.node) mem)
    obtain ⟨original,used,same⟩ := List.mem_map.mp node
    exact occupancy_stored w ok fit raw stored r original used same
  have valid := valid_via_parents stored.wellFormed actual localCheck parents
  have fresh := authenticated_fresh stored.wellFormed stored.extension (fun r mem => ⟨valid r mem,actual r mem⟩) parents
  apply all_roots_fit stored.wellFormed stored.extension input (fun r member => by
    obtain ⟨queue,rep,_,bound⟩ := fresh r member
    exact ⟨queue,rep,bound⟩)
  obtain ⟨ordered,used,ids,size⟩ := native_allocation_frontier w ok fit raw
  rw [(native_initial_frontier w fit raw).2] at ids size
  intro i afterStart within
  have range : i ∈ ordered.map (fun r => Address.toNat r.node.node.pointer) := by
    rw [ids,List.mem_range'_1]
    rw [stored.frontier,size] at within
    omega
  obtain ⟨n,m,ptr⟩ := List.mem_map.mp range
  have checkedNode := tickets.mem_iff.mp (List.mem_map_of_mem (f := fun r : WriteAllocation.Step SP1Field => r.node.node) (used.mem_iff.mp m))
  obtain ⟨r,found,eq⟩ := List.mem_map.mp checkedNode
  exact ⟨r,found,(congrArg (fun node : NodeRecord SP1Field => Address.toNat node.pointer) eq).trans ptr⟩

end SP1Clean.Export.WriteObservationAssembly
