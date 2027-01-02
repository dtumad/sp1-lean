module

public import SP1Clean.Export.HintOccupancyOrigins
import SP1Clean.Proofs.Operations.HintOccupancySoundness

/-! # Matching the mandatory fresh checks to their allocating rows

The source ticket has unit multiplicity exactly on real slot-114 rows. Matching it
against the appended table counts all active occurrences, including zero-reader nodes.
-/

public section

open Clean hiding Table Step

namespace SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
open Circuit Air.Flat Semantics Semantics.HintQueue HintNodeOccupancy WriteObservationAssembly

private theorem ticket_roles (limits : ResourceLimits) (t : Table SP1Field) (role : t.component = stepComponent limits) :
    t.interactionsWith nodeTicket.toRaw = (guardedInputs Step t).map (fun r => nodeTicket.pulledIfValue r.2 r.1.node) := by
  rw [guardedInputs,List.map_map,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  change t.component.operations.interactionValuesWith nodeTicket.toRaw (t.environment row) = _
  rw [role,Operations.interactionValuesWith_eq_filter,physical_values]
  simp [Step.values,Channel.pulledIfValue,Channel.pushedIfValue,
    show (channel (p := SP1Prime)).toRaw ≠ nodeTicket.toRaw from fun h => (by decide : "sp1.native.hint_suffix_occupancy" ≠ "sp1.native.hint_suffix_node") (congrArg RawChannel.name h)]

private theorem allocator_tickets (t : Table SP1Field) (role : t.component = AllocationSource.component) :
    t.interactionsWith nodeTicket.toRaw = (guardedInputs WriteAllocation.Step t).map (fun r => nodeTicket.pushedIfValue r.2 r.1.node.node) := by
  rw [guardedInputs,List.map_map,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro row _
  change t.component.operations.interactionValuesWith nodeTicket.toRaw (t.environment row) = _
  rw [role]
  exact AllocationSource.issued _

private theorem allocator_bool (t : Table SP1Field) (role : t.component = AllocationSource.component) (checked : t.Constraints)
    (r) (mem : r ∈ guardedInputs WriteAllocation.Step t) : IsBool r.2 := by
  obtain ⟨row,real,rfl⟩ := List.mem_map.mp mem
  have decorated := checked row real
  rw [role] at decorated
  have original : WriteAllocation.stepComponent.operations.ConstraintsHold (t.environment row) := by
    simpa only [Operations.ConstraintsHold,AllocationSource.sameRows.constraints,AllocationSource.sameRows.lookups] using decorated
  let I := ProvablePair WriteAllocation.Step field
  let input := varFromOffset I (F := SP1Field) 0
  have bit := Guarded.activity_of_constraints WriteAllocation.stepCircuit WriteAllocation.stepSupported input (size I)
    (t.environment row) ((Component.constraintsHold_iff _).mp original)
  simpa only [Guarded.eval_activity,input,eval_varFromOffset_valueFromOffset,I] using bit

/-- Raw acceptance on the installed shard enforces a permutation of the two active lists of
complete node records, including pointer, tail and unpadded length. -/
theorem witness_tickets (ctx : InstalledAssembly.Context) (w : EnsembleWitness (assembly ctx))
    (checked : w.Constraints) (fit : w.InteractionsFit .logUp) (balance : w.Balanced .logUp)
    {fixed dynamic : Table SP1Field} (pair : w.tables.drop (marked ctx).tables.length = [fixed,dynamic])
    (first : fixed.component = source ctx.source.host.io.hints) (second : dynamic.component = stepComponent ctx.limits) :
    let markedWitness := (appended ctx).project w
    let slot := markedAllocator ctx
    let oldRows := enabledInputs (guardedInputs WriteAllocation.Step (slot.table markedWitness))
    let newRows := enabledInputs (guardedInputs Step dynamic)
    (oldRows.map (·.node.node)).Perm (newRows.map Step.node) := by
  intro markedWitness slot oldRows newRows
  have oldOk := (appended ctx).constraints w ((preserved ctx).lookupFree (prior_free ctx)) checked
  have newOk : dynamic.Constraints := checked dynamic (List.mem_of_mem_drop (pair ▸ List.mem_cons_of_mem _ List.mem_cons_self))
  let old := slot.table markedWitness
  let oldPhys := guardedInputs WriteAllocation.Step old
  let newPhys := guardedInputs Step dynamic
  have oldBit (r) (m : r ∈ oldPhys) : IsBool r.2 := allocator_bool old (slot.table_component _) (slot.table_constraints _ oldOk) r m
  have newBit (r) (m : r ∈ newPhys) : IsBool r.2 := by
    obtain ⟨row,real,rfl⟩ := List.mem_map.mp m
    have constraint := newOk row real
    rw [second] at constraint
    exact (step_valid_of_parent _ _ constraint).1
  have silent : fixed.interactionsWith nodeTicket.toRaw = [] := by
    apply fixed.interactionsWith_nil_of_channel_not_mem
    rw [first]
    change nodeTicket.toRaw ∉ [channel.toRaw]
    exact fun used => (by decide : "sp1.native.hint_suffix_node" ≠ "sp1.native.hint_suffix_occupancy") (congrArg RawChannel.name (List.mem_singleton.mp used))
  have paid := EnsembleWitness.balancedChannels_of_balanced fit balance nodeTicket.toRaw
    (show nodeTicket.toRaw ∈ (assembly ctx).channels from List.mem_cons_self)
  change BalancedInteractions (w.interactionsWith nodeTicket.toRaw) at paid
  rw [(appended ctx).ledger,ticket_only,pair] at paid
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,silent,List.nil_append] at paid
  change BalancedInteractions (old.interactionsWith _ ++ dynamic.interactionsWith _) at paid
  rw [allocator_tickets old (slot.table_component _),ticket_roles _ dynamic second] at paid
  have perm := nodeTicket.gated_perm_of_balanced oldPhys Prod.snd (fun r => r.1.node.node)
    newPhys Prod.snd (fun r => r.1.node) oldBit newBit paid
  simpa only [oldRows,newRows,oldPhys,newPhys,old,enabledInputs,List.map_map,Function.comp_def] using perm

end SP1Clean.Export.NativeShard.SpatialReads.HintPeaks
