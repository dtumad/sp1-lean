module

public import SP1Clean.Export.NativeQueuePositions
import SP1Clean.Export.WriteDirectNode

/-! # Semantic lists at native queue-allocation endpoints -/

public section

open Clean hiding Step

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Channels Semantics Semantics.HintQueue Soundness HostHintReadCPU WriteSourceRegistry WriteEffects WriteAllocation
variable {image : ProgramImage} {source target : ExecutionSnapshot} {w : EnsembleWitness (native image source target)}
attribute [local irreducible] withSources preprocessing assembly SnapshotMemoryEnsemble.inventory OrderedMemoryEnsemble.Inventory.views
  HostLocalCore.tables LocalCore.tables

private theorem header_unique (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {a b : Open SP1Field} (ma : a ∈ (allocationInputs (observed w)).1) (mb : b ∈ (allocationInputs (observed w)).1)
    (same : a.ticket = b.ticket) : a = b := by
  have stamp (o : Open SP1Field) (m : o ∈ (allocationInputs (observed w)).1) :
      Address.toNat o.ticket.clock = HostQueueOrder.time o.outgoing := by
    have valid := allocation_header_valid _ ((observed_constraints w).mp checked) o m
    rw [valid.2.2.1]
    exact o.timestamp.time valid.2.1
  exact List.inj_on_of_nodup_map (native_allocation_clock_unique w checked fit raw) ma mb
    ((stamp a ma).symm.trans ((congrArg (fun t : QueueTicket SP1Field => Address.toNat t.clock) same).trans (stamp b mb)))

private theorem prepend_walk {store : Store} (wellFormed : WellFormed store)
    {rows : List (Step SP1Field)} {added : List Bytes}
    (records : List.Forall₂ (fun (n : Step SP1Field) bytes => n.Valid ∧
      node? store (Address.toNat n.node.node.pointer) = some ⟨bytes,Address.toNat n.node.node.tail⟩) rows added)
    {start finish : Cursor SP1Field} (walk : Multiset.Walk.IsWalk (fun n : Step SP1Field => (n.before,n.after)) start finish rows)
    {before : List Bytes} (prior : Represents store (Address.toNat start.state.head) before) :
    Represents store (Address.toNat finish.state.head) (added.reverse ++ before) := by
  induction records generalizing start before with
  | nil =>
    change start = finish at walk
    exact walk ▸ prior
  | @cons n bytes _ _ pair _ ih =>
    obtain ⟨first,rest⟩ := walk
    subst start
    have tail := pair.1.2.1.2.2.2.1
    have node := pair.2
    rw [tail] at node
    have after : Represents store (Address.toNat n.after.state.head) (bytes :: before) :=
      .cons node (wellFormed _ _ node) prior
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih rest after

/-- Every buffer in a genuine returned batch is prepended in the released order.
The input head can denote an arbitrary surviving queue, including an empty one. -/
theorem ReturnedBatchAt.represents {store : Store} (stored : PersistentQueue w store)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {d : Dispatch SP1Field} (batch : ReturnedBatchAt w store d) (header : Open SP1Field) (live : header ∈ (allocationInputs (observed w)).1)
    (same : header.ticket = d.ticket d.flags) :
    ∃ reply, (WriteStreams.fromEndpoints source.host target.host).hooks[Address.toNat d.previous.replies]? = some reply ∧
      ∀ before, Represents store (Address.toNat header.previous.head) before →
        Represents store (Address.toNat header.outgoing.head) (reply.hints ++ before) := by
  obtain ⟨call,m,ticket,reply,rows,found,walk,len,physical,nodes⟩ := batch
  obtain rfl := header_unique checked fit raw m live (ticket.trans same.symm)
  refine ⟨reply,found,?_⟩
  intro before prior
  have records : List.Forall₂ (fun (n : Step SP1Field) bytes => n.Valid ∧
      node? store (Address.toNat n.node.node.pointer) = some ⟨bytes,Address.toNat n.node.node.tail⟩) rows reply.hints.reverse := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simpa only [List.length_reverse] using len,?_⟩
    intro i hi hj
    have ⟨_,_,_,bytes,atHint,atNode⟩ := nodes ⟨i,hi⟩
    have valid := (allocation_endpoints w checked fit raw).2 _ (physical _ (List.getElem_mem hi))
    refine ⟨valid,?_⟩
    simp only [List.get_eq_getElem,List.getElem_reverse]
    change reply.hints[rows.length - (i + 1)]? = some bytes at atHint
    rw [len] at atHint
    have bound : reply.hints.length - 1 - i < reply.hints.length := by omega
    have idx : reply.hints.length - (i + 1) = reply.hints.length - 1 - i := by omega
    rw [idx,List.getElem?_eq_getElem bound] at atHint
    simpa only [Option.some.inj atHint] using atNode
  have applied := prepend_walk stored.wellFormed records walk prior
  rw [List.reverse_reverse] at applied
  exact applied

/-- A genuine direct WRITE adds exactly its authenticated guest buffer and leaves the
prior represented queue at the new node's tail. -/
theorem native_direct_prepend {store : Store} (stored : PersistentQueue w store)
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    {d : Dispatch SP1Field} (md : d ∈ allocatingDispatches (observed w)) (direct : d.flags.direct = 1)
    {header : Open SP1Field} (live : header ∈ (allocationInputs (observed w)).1) (same : header.ticket = d.ticket d.flags)
    {node : Node} (read : node? store (Address.toNat d.pointer) = some node)
    {before : List Bytes} (prior : Represents store (Address.toNat header.previous.head) before) :
    Represents store (Address.toNat header.outgoing.head) (node.bytes :: before) := by
  obtain ⟨call,mc,ticket,n,mn,walk,_,ptr,_,other,lookup,_,tail⟩ := native_direct_node w checked fit raw stored d md direct
  obtain rfl := header_unique checked fit raw mc live (ticket.trans same.symm)
  obtain rfl := Option.some.inj (read.symm.trans lookup)
  have v := (allocation_endpoints w checked fit raw).2 n mn
  have record : node? store (Address.toNat n.node.node.pointer) = some ⟨node.bytes,Address.toNat n.node.node.tail⟩ := by
    rw [ptr,read,← tail]
  have all : List.Forall₂ (fun (r : Step SP1Field) bytes => r.Valid ∧
      node? store (Address.toNat r.node.node.pointer) = some ⟨bytes,Address.toNat r.node.node.tail⟩) [n] [node.bytes] :=
    .cons ⟨v,record⟩ .nil
  exact prepend_walk stored.wellFormed all walk prior

end SP1Clean.Export.WriteObservationAssembly
