module

public import SP1Clean.Export.WriteAllocationWalks
public import SP1Clean.Proofs.Operations.QueueAllocationEdges
public import SP1Clean.Soundness.HostHintReadLocalQueue
import ToClean.Air.MessageFilter

/-! # Global queue order with allocating WRITEs and ordinary hint handlers

The published source and target boundary tokens, fixed target seal, HINT_READ, both
HINT_LEN variants and the allocation headers share the same physical state ledger.
-/

public section

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Soundness WriteSourceRegistry HostHintQueue WriteAllocation
attribute [local instance 2000] FiniteField.instDecidableEq
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : State SP1Field}

/-- HINT_READ and both HINT_LEN families, with the concrete registry identity and the
canonical environment of each original physical row. -/
@[expose] def physicalHintHandlerRows (w : EnsembleWitness (preprocessing image source target final)) : List (HostQueueOrder.Row (p := SP1Prime)) :=
  TransitionView.readIndexedRows HostQueueOrder.indices (HostHintReadLocal.queueTables (hostWitness (supervisor w)))

/-- Queue operations contributed by enabled HINT handlers in their original physical order. -/
@[expose] def hintHandlerRows (w : EnsembleWitness (preprocessing image source target final)) : List (HostQueueOrder.Row (p := SP1Prime)) :=
  HostQueueOrder.activeRows (HostHintReadLocal.queueTables (hostWitness (supervisor w)))

/-- Local assertions hold at every physical HINT environment, including disabled padding. -/
theorem physicalHintHandler_constraints (w : EnsembleWitness (preprocessing image source target final))
    (checked : w.Constraints) (r : HostQueueOrder.Row (p := SP1Prime)) (member : r ∈ physicalHintHandlerRows w) :
    (HostQueueOrder.view r.1).component.operations.ConstraintsHold r.2 := by
  let orig : EnsembleWitness (HostObserved.ensemble image source target final) := supervisor w
  let host := hostWitness orig
  have hc := HostHintQueueBoundary.projected_constraints _
    (HostFinalMemory.baseWitness_constraints _ (HostObserved.baseWitness_constraints orig (supervisor_constraints w checked)))
  exact TransitionView.readIndexedRows_constraints HostQueueOrder.indices
    (fun i => (HostQueueOrder.view (p := SP1Prime) i).component) (HostHintReadLocal.queueTables host)
    (HostHintReadLocal.queueTables_aligned host) (fun t m => hc t (HostHintReadLocal.queueTables_mem host t m)) r member

/-- Each physical HINT row reserves both signed queue sites, including at zero activity. -/
@[expose] def hintQueueValues (r : HostQueueOrder.Row (p := SP1Prime)) : List (Interaction SP1Field) :=
  let gate := r.2 (HostQueueOrder.view r.1).activity
  [stateChannel.pulledIfValue gate (HostQueueOrder.edge r).1,
   stateChannel.pushedIfValue gate (HostQueueOrder.edge r).2]

private theorem active_hint_values (w : EnsembleWitness (preprocessing image source target final))
    (checked : w.Constraints) :
    (((physicalHintHandlerRows w).flatMap hintQueueValues).filter fun i => decide (i.mult ≠ 0)) =
      (hintHandlerRows w).flatMap (fun (r : HostQueueOrder.Row (p := SP1Prime)) =>
        [stateChannel.pulledValue (HostQueueOrder.edge r).1, stateChannel.pushedValue (HostQueueOrder.edge r).2]) := by
  apply stateChannel.gatedPairs_filter_nonzero (physicalHintHandlerRows w)
    (fun r => r.2 (HostQueueOrder.view r.1).activity) HostQueueOrder.edge
  intro r member
  exact (HostQueueOrder.view r.1).activity_of_constraints r.2 (physicalHintHandler_constraints w checked r member)

private abbrev original (w : EnsembleWitness (preprocessing image source target final)) :
    EnsembleWitness (HostObserved.ensemble image source target final) := supervisor w

attribute [local irreducible] withSources preprocessing

private theorem supervisor_queue (w : EnsembleWitness (preprocessing image source target final)) :
    ((supervisor w).interactionsWith stateChannel.toRaw).Perm
      ((physicalHintHandlerRows w).flatMap hintQueueValues ++
       [stateChannel.pushedValue (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints),
        stateChannel.pulledValue final]) := by
  let orig := original w
  let memory := HostObserved.baseWitness orig
  let boundary := HostFinalMemory.baseWitness memory
  let host := hostWitness orig
  let ch := (stateChannel (p := SP1Prime)).toRaw
  have regs : ch ∈ HostLocalCore.registry image source
      (HintReadWordChip.stateChannel.toRaw :: HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by
    simp [ch,HostLocalCore.registry,HostFinalMemory.sourceChannels,LocalCore.baseEnsemble,sp1Ensemble_channels]
  have diff {other : RawChannel SP1Field} (h : (other.name == ch.name) = false) : ch ≠ other :=
    fun eq => by rw [← eq,beq_self_eq_true] at h; contradiction
  have fm := HostFinalMemory.baseWitness_silent_interactions memory ch (List.mem_append_left _ (List.mem_append_left _ regs))
    (diff rfl) (diff rfl) (diff rfl)
  have obs := HostObserved.baseWitness_interactions orig ch
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ regs))) (diff rfl) (diff rfl)
  have split := HostHintQueueBoundary.queue_ledger boundary
    (HostHintQueueBoundary.source_queue_silent (p := SP1Prime) (source := source)
      (extra := FinalMemoryChecks.checkTables target.sail.memorySnapshot))
  change (orig.interactionsWith ch).Perm _
  rw [← obs,← fm]
  apply split.trans
  change ((HostHintReadLocal.queueTables host).flatMap _ ++ _).Perm _
  rw [HostQueueOrder.interactions _ (HostHintReadLocal.queueTables_aligned host)]
  exact .refl _

/-- The complete signed queue ledger. The old boundary pair, three ordinary handler
families, singleton rebase and all guarded allocator state replacements occur exactly once. -/
theorem allocation_queue_ledger (w : EnsembleWitness (preprocessing image source target final)) :
    let ch := (stateChannel (p := SP1Prime)).toRaw
    (w.interactionsWith ch).Perm
      (((physicalHintHandlerRows w).flatMap hintQueueValues ++
       [stateChannel.pushedValue (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints),stateChannel.pulledValue final]) ++
       (((slot image source target final 11).table w).interactionsWith ch ++
        ((slot image source target final 15).table w).interactionsWith ch)) := by
  let ch := (stateChannel (p := SP1Prime)).toRaw
  have support : selectedSlots source target ch = [11,15] := rfl
  have eq := selected_ledger w ch (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))
  simp only [support,List.flatMap_cons,List.flatMap_nil,List.append_nil] at eq
  change (w.interactionsWith ch).Perm _
  rw [eq]
  exact (supervisor_queue w).append_right _

/-- The fixed seal exposes the last genuine global queue state of the segment. -/
@[expose] def finalQueue (w : EnsembleWitness (preprocessing image source target final)) : State SP1Field :=
  let s := slot image source target final 11
  HostHintSnapshot.Seal.physicalState target.host.io.hints (s.table w) (s.table_component w)

/-- Each actual queue operation is a tagged ordinary handler or an allocating WRITE.
The row tags survive ordering and allow the allocation walks to be joined at their physical calls. -/
abbrev QueueOperation := HostQueueOrder.Row (p := SP1Prime) ⊕ Open SP1Field

/-- Source and target states published on the global hint queue, including its clock and frontier. -/
@[expose] def queueEdge : QueueOperation → State SP1Field × State SP1Field :=
  Sum.elim HostQueueOrder.edge (fun r => (r.previous,r.outgoing))

/-- Unordered physical inventory used to recover chronological queue operations. -/
@[expose] def queueOperations (w : EnsembleWitness (preprocessing image source target final)) : List QueueOperation :=
  (hintHandlerRows w).map Sum.inl ++ (allocationInputs w).1.map Sum.inr

private abbrev closing (target : ExecutionSnapshot) : State SP1Field :=
  SP1Clean.HostHintQueueBoundary.initial target.host.io.hints

private def pairValues (e : State SP1Field × State SP1Field) : List (Interaction SP1Field) :=
  [stateChannel.pulledValue e.1, stateChannel.pushedValue e.2]

private theorem rebase_grouped (initial publicEnd actualEnd : State SP1Field) (hs alloc : List (State SP1Field × State SP1Field)) :
    ((hs.flatMap pairValues ++ [stateChannel.pushedValue initial,stateChannel.pulledValue publicEnd]) ++
      ([stateChannel.pulledValue actualEnd,stateChannel.pushedValue publicEnd] ++ alloc.flatMap pairValues)).Perm
      (stateChannel.transitionLedger initial publicEnd ((actualEnd,publicEnd)::(hs ++ alloc)) id) := by
  apply Multiset.coe_eq_coe.mp
  simp only [Channel.transitionLedger,List.flatMap_cons,List.flatMap_append,id_eq,← Multiset.coe_add]
  ac_rfl

private theorem two_sites {α : Type} (rows : List α) (f : α → List (Interaction SP1Field)) (h : ∀ x, (f x).length = 2) :
    (rows.flatMap f).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons]; omega

/-- Every physical handler and allocation row contributes two signed queue sites, even when
disabled. Removing only zero multiplicities leaves the complete transition ledger, including
the boundary rebase from the private terminal cursor to the published closing state. -/
theorem physical_queue_inventory (w : EnsembleWitness (preprocessing image source target (closing target)))
    (checked : w.Constraints) :
    let ch := (stateChannel (p := SP1Prime)).toRaw
    let edges := (finalQueue w,closing target) :: (queueOperations w).map queueEdge
    (w.interactionsWith ch).length =
        2 * (physicalHintHandlerRows w).length + 2 * ((slot image source target (closing target) 15).table w).length + 4 ∧
      ((w.interactionsWith ch).filter fun i => decide (i.mult ≠ 0)).Perm
        (stateChannel.transitionLedger (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) (closing target) edges id) := by
  let terminal := slot image source target (closing target) 11
  let o := slot image source target (closing target) 15
  let ch := (stateChannel (p := SP1Prime)).toRaw
  let os := guardedInputs Open (o.table w)
  have grouped := allocation_queue_ledger w
  have sealed := HostHintSnapshot.Seal.physical_queue_ledger target.host.io.hints (terminal.table w)
    (terminal.table_component w) (terminal.table_constraints w checked)
  change (terminal.table w).interactionsWith ch =
    [stateChannel.pulledValue (finalQueue w),stateChannel.pushedValue (closing target)] at sealed
  have ol : (o.table w).interactionsWith ch = os.flatMap queueValues := by
    simp only [Table.interactionsWith,os,guardedInputs,List.flatMap_map,o.table_component w]
    exact List.flatMap_congr fun row _ => openInput_queue _
  change (w.interactionsWith ch).Perm ((_ ++ _) ++ ((terminal.table w).interactionsWith ch ++ (o.table w).interactionsWith ch)) at grouped
  rw [sealed,ol] at grouped
  have flags : ∀ r ∈ os, IsBool r.2 := by
    intro r member
    obtain ⟨row,m,rfl⟩ := List.mem_map.mp member
    have valid := o.table_constraints w checked row m
    rw [o.table_component w] at valid
    exact (openInput_valid _ valid).1
  have calls := stateChannel.gatedPairs_filter_nonzero os Prod.snd (fun r => (r.1.previous,r.1.outgoing)) flags
  change ((os.flatMap queueValues).filter _) = _ at calls
  have activeEq : enabledInputs os = (os.filter fun r => decide (r.2 = 1)).map Prod.fst := by
    unfold enabledInputs
    apply congrArg (List.map Prod.fst)
    apply congrArg (fun f => os.filter f)
    funext x
    exact congrArg (@decide _) (Subsingleton.elim _ _)
  let hs := (hintHandlerRows w).map HostQueueOrder.edge
  let alloc := (enabledInputs os).map fun r => (r.previous,r.outgoing)
  have edgeEq : (queueOperations w).map queueEdge = hs ++ alloc := by
    simp only [queueOperations,queueEdge, List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,hs,alloc]
    rfl
  dsimp only
  constructor
  · have n : os.length = (o.table w).length := List.length_map ..
    rw [grouped.length_eq]
    simp only [List.length_append,two_sites _ hintQueueValues (fun _ => rfl),two_sites _ queueValues (fun _ => rfl),
      List.length_cons,List.length_nil,n]
    dsimp only [o]
    omega
  · rw [edgeEq]
    apply (grouped.filter (fun i => decide (i.mult ≠ 0))).trans
    simp only [List.filter_append,active_hint_values w checked,calls]
    have ends (a b : State SP1Field) :
        ([stateChannel.pushedValue a,stateChannel.pulledValue b].filter fun i => decide (i.mult ≠ 0)) =
          [stateChannel.pushedValue a,stateChannel.pulledValue b] := by simp [Channel.pulledValue,Channel.pushedValue]
    have back (a b : State SP1Field) :
        ([stateChannel.pulledValue a,stateChannel.pushedValue b].filter fun i => decide (i.mult ≠ 0)) =
          [stateChannel.pulledValue a,stateChannel.pushedValue b] := by simp [Channel.pulledValue,Channel.pushedValue]
    rw [ends,back]
    simpa only [hs,alloc,activeEq,List.flatMap_map,Function.comp_def,pairValues] using
      (rebase_grouped (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints) (closing target) (finalQueue w) hs alloc)

/-- Generated queue edges fund the full physical LogUp ledger whenever their endpoints telescope.
The capacity test uses the two sites of every physical row, including zero multiplicities. -/
theorem allocation_queue_funded (w : EnsembleWitness (preprocessing image source target (closing target)))
    (checked : w.Constraints)
    (links : (SP1Clean.HostHintQueueBoundary.initial source.host.io.hints :: (queueOperations w).map (fun r => (queueEdge r).2)).Perm
      (finalQueue w :: (queueOperations w).map (fun r => (queueEdge r).1))) :
    LogUpBalanced (w.interactionsWith (stateChannel (p := SP1Prime)).toRaw) := by
  obtain ⟨_, grouped⟩ := physical_queue_inventory w checked
  let initial : State SP1Field := SP1Clean.HostHintQueueBoundary.initial source.host.io.hints
  let edges := (finalQueue w,closing target) :: (queueOperations w).map queueEdge
  have matched : (initial :: edges.map Prod.snd).Perm (closing target :: edges.map Prod.fst) := by
    simp only [edges,List.map_cons,List.map_map,Function.comp_def]
    exact (List.Perm.swap _ _ _).trans (links.cons _)
  have unit := (stateChannel.transitionLedger_balanced_iff initial (closing target) edges id).mpr matched
  have paid := unit.logUp_of_isBool (by
    intro i member
    simp only [Channel.transitionLedger,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at member
    rcases member with (rfl | rfl) | ⟨r,_,rfl | rfl⟩ <;> exact Or.inr rfl)
  intro msg
  rw [← balanceOf_filter_nonzero, balanceOf_perm grouped]
  exact paid msg

/-- Raw native acceptance anchors the complete typed queue-operation inventory between the
incoming fixed state and the private terminal state exposed by the physical seal. -/
theorem native_queue_endpoints (w : EnsembleWitness (native image source target)) (checked : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w) :
    let seen := observed w
    let opening := SP1Clean.HostHintQueueBoundary.initial (p := SP1Prime) source.host.io.hints
    (opening :: (queueOperations seen).map (fun r => (queueEdge r).2)).Perm
      (finalQueue seen :: (queueOperations seen).map (fun r => (queueEdge r).1)) := by
  let seen := observed w
  let ch := (stateChannel (p := SP1Prime)).toRaw
  let terminal := slot image source target (closing target) 11
  have used : ch ∈ (preprocessing image source target (closing target)).channels := by
    apply (preprocessing image source target (closing target)).tables_channels _ (terminal.component_eq ▸ List.getElem_mem terminal.index.isLt)
    exact List.mem_of_getElem? (i := 0) rfl
  have paid := observed_effect_balance w fit raw ch used (of_decide_eq_true rfl)
  obtain ⟨_,grouped⟩ := physical_queue_inventory seen ((observed_constraints w).mp checked)
  have settled := BalancedInteractions.of_perm paid.filter_nonzero grouped
  have matched := (stateChannel.transitionLedger_balanced_iff _ _ _ id).mp settled
  simp only [List.map_cons,List.map_map,Function.comp_def,id_eq] at matched
  exact List.Perm.cons_inv ((List.Perm.swap _ _ _).trans matched)

end SP1Clean.Export.WriteObservationAssembly
