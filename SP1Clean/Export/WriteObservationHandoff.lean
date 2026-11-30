import ToClean.Air.AppendedAuthentication
import SP1Clean.Export.WriteObservationSources

/-! # Exact physical handoff ledgers for chronological host-call decoding -/

namespace SP1Clean.Export.WriteObservationAssembly

open Circuit Air.Flat Semantics Soundness WriteProbe WriteSourceRegistry

private abbrev F := ZMod SP1Prime

variable (image : ProgramImage) (source target : ExecutionSnapshot) (final : HostHintQueue.State F)

/-- The eighth handler receives WRITE calls at this physical packet slot. -/
def packetSlot : TableSlot (preprocessing image source target final).tables WritePacket.component :=
  slot image source target final 2

variable {image source target final}

/-- Original host channels outside the three outgoing Memory protocols and the two
ordinary observation protocols retain their complete ledger, including the public endpoints. -/
theorem host_boundary_ledger (w : EnsembleWitness (HostObserved.ensemble image source target final)) (ch : RawChannel F)
    (reg : ch ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot))
    (apart : ch.name ∉ [(FinalMemoryValue.channel (p := SP1Prime) false).name,(FinalMemoryValue.channel (p := SP1Prime) true).name,
      (FinalMemoryChange.channel (p := SP1Prime)).name,(InstructionReceipt.channel (p := SP1Prime)).name,
      (SP1Clean.OrdinaryObservation.stateChannel (p := SP1Prime)).name]) :
    (HostFinalMemory.baseWitness (HostObserved.baseWitness w)).interactionsWith ch = w.interactionsWith ch := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at apart
  have eqn := HostFinalMemory.baseWitness_silent_interactions (HostObserved.baseWitness w) ch
    (List.mem_append_left _ (List.mem_append_left _ reg))
    (ne_of_apply_ne RawChannel.name apart.1) (ne_of_apply_ne RawChannel.name apart.2.1) (ne_of_apply_ne RawChannel.name apart.2.2.1)
  exact eqn.trans (HostObserved.baseWitness_interactions w ch
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ reg)))
    (ne_of_apply_ne RawChannel.name apart.2.2.2.1) (ne_of_apply_ne RawChannel.name apart.2.2.2.2))

/-- Restoring the original Memory/Sail wrappers retains the complete bank ledger and both fixed endpoints. -/
theorem bank_boundary_ledger (w : EnsembleWitness (HostObserved.ensemble image source target final)) (d : Bool) :
    (HostFinalMemory.baseWitness (HostObserved.baseWitness w)).interactionsWith (HostCommitChip.stateChannel d).toRaw = w.interactionsWith (HostCommitChip.stateChannel d).toRaw := by
  let ch := (HostCommitChip.stateChannel (p := SP1Prime) d).toRaw
  have reg : ch ∈ HostLocalCore.registry image source (HintReadWordChip.stateChannel.toRaw ::
      HostFinalMemory.sourceChannels (p := SP1Prime) target.sail.memorySnapshot) := by
    cases d <;> simp [ch, HostLocalCore.registry, HostFinalMemory.sourceChannels]
  exact host_boundary_ledger w ch reg (by cases d <;> decide)

attribute [local irreducible] base withSources preprocessing

/-- A channel unused by the observer suffix retains its exact original signed ledger. -/
theorem unchanged_ledger (w : EnsembleWitness (preprocessing image source target final)) (ch : RawChannel F)
    (original : ch ≠ readbackChannel.toRaw)
    (unused : ch.name ∉ (tables source target).flatMap (fun c => c.circuit.channels.map RawChannel.name)) :
    w.interactionsWith ch = (supervisor w).interactionsWith ch := by
  apply ((appended image source target final).ledger_of_silent w ch ?_).trans (project_ledger _ ch original).symm
  intro c declared used
  exact unused (List.mem_flatMap.mpr ⟨c, declared, List.mem_map_of_mem used⟩)

/-- The HINT_READ transfer cursor retains the original chronological handoff ledger. -/
theorem hintCursor_ledger (w : EnsembleWitness (preprocessing image source target final)) :
    w.interactionsWith HintReadWordChip.stateChannel.toRaw =
      (supervisor w).interactionsWith HintReadWordChip.stateChannel.toRaw :=
  unchanged_ledger w _ (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))
    (of_decide_eq_true rfl)

private theorem silent {cs : List (Component F)} {ch : RawChannel F}
    (absent : ch.name ∉ cs.flatMap (fun c => c.circuit.channels.map RawChannel.name)) :
    ∀ c ∈ cs, ch ∉ c.circuit.channels :=
  fun c member used => absent (List.mem_flatMap.mpr ⟨c, member, List.mem_map_of_mem used⟩)

private theorem flatMap_selected {α β : Type} (xs : List α) (used : α → Bool) (ledger : α → List β)
    (absent : ∀ x ∈ xs, used x = false → ledger x = []) :
    xs.flatMap ledger = (xs.filter used).flatMap ledger := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y member => absent y (List.mem_cons_of_mem x member))
    cases enabled : used x <;> simp [enabled, tail, absent x List.mem_cons_self]

/-- Physical suffix slots declaring a channel, in installation order. -/
def selectedSlots (source target : ExecutionSnapshot) (ch : RawChannel F) : List (Fin 19) :=
  (List.finRange 19).filter fun i => ((tables source target)[i.val].circuit.channels.map RawChannel.name).contains ch.name

/-- Evaluate a generated observer suffix at every declaring slot in registry order.
The selection preserves repeated and zero-weight row occurrences. -/
theorem selected_suffix_ledger {source target : ExecutionSnapshot} (xs : List (Table F))
    (registry : xs.map Table.component = tables source target) (ch : RawChannel F) :
    xs.flatMap (·.interactionsWith ch) = (selectedSlots source target ch).flatMap
      (fun i => (xs[i.val]?.toList).flatMap (·.interactionsWith ch)) := by
  have size : xs.length = 19 := (List.length_map ..).symm.trans (congrArg List.length registry)
  let row (i : Fin 19) := xs[i.val]'(size.symm ▸ i.isLt)
  have rows : (List.finRange 19).map row = xs := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_finRange,size]
    · intro i left right
      simp only [List.getElem_map,List.getElem_finRange,row,Fin.val_cast]
  have slots (i : Fin 19) : xs[i.val]? = some (row i) := List.getElem?_eq_getElem (size.symm ▸ i.isLt)
  have component (i : Fin 19) : (row i).component = (tables source target)[i.val] := by
    have eq := congrArg (fun cs : List (Component F) => cs[i.val]?) registry
    simpa only [List.getElem?_map,slots,Option.map_some,List.getElem?_eq_getElem (show i.val < (tables source target).length from i.isLt),Option.some.injEq] using eq
  calc
    _ = (List.finRange 19).flatMap (fun i => (row i).interactionsWith ch) := by
      conv_lhs => rw [← rows]
      rw [List.flatMap_map]
    _ = (selectedSlots source target ch).flatMap (fun i => (row i).interactionsWith ch) := by
      apply flatMap_selected
      intro i _ missing
      apply Table.interactionsWith_nil_of_channel_not_mem
      rw [component]
      intro present
      exact Bool.noConfusion ((List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) present)).symm.trans missing)
    _ = _ := by simp only [slots,Option.toList_some,List.flatMap_singleton]

/-- The complete original supervisor ledger followed by all participating physical suffix tables. -/
theorem selected_ledger (w : EnsembleWitness (preprocessing image source target final)) (ch : RawChannel F)
    (distinct : ch ≠ readbackChannel.toRaw) :
    w.interactionsWith ch = (supervisor w).interactionsWith ch ++
      (selectedSlots source target ch).flatMap (fun i => ((slot image source target final i).table w).interactionsWith ch) := by
  let install := appended image source target final
  let physical := fun i => (slot image source target final i).table w
  have size := congrArg List.length (install.suffix_components w)
  rw [List.length_map] at size
  have rows : w.tables.drop (withSources image source target final).tables.length = (List.finRange 19).map physical := by
    apply List.ext_getElem
    · rw [size, List.length_map, List.length_finRange]; rfl
    · intro i hi hj
      simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange]
      rfl
  rw [install.ledger, rows, List.flatMap_map]
  apply congrArg₂ List.append (project_ledger _ ch distinct).symm
  apply flatMap_selected
  intro i _ missing
  apply Table.interactionsWith_nil_of_channel_not_mem
  rw [(slot image source target final i).table_component w]
  intro present
  exact Bool.noConfusion ((List.contains_iff_mem.mpr (List.mem_map_of_mem (f := RawChannel.name) present)).symm.trans missing)

/-- A fresh protocol is funded entirely inside its own declared physical suffix slots.
The equality includes disabled interactions, repeated messages and both directions. -/
theorem fresh_slots_ledger (w : EnsembleWitness (preprocessing image source target final)) (ch : RawChannel F)
    (registered : ch ∈ channels) (distinct : ch ≠ readbackChannel.toRaw) :
    w.interactionsWith ch = (selectedSlots source target ch).flatMap
      (fun i => ((slot image source target final i).table w).interactionsWith ch) := by
  rw [selected_ledger w ch distinct]
  have projected := project_ledger ((appended image source target final).project w) ch distinct
  change (supervisor w).interactionsWith ch = _ at projected
  rw [projected, EnsembleWitness.interactionsWith_nil_of_not_registered _ _ (protocol_fresh image source target final ch registered),
    List.nil_append]

/-- The WRITE metadata channel is registered on the observer ensemble. -/
theorem record_registered : (WriteEffects.recordChannel (p := SP1Prime)).toRaw ∈ channels := List.mem_of_getElem? (i := 8) rfl

/-- All signed occurrences on the metadata bus, including the three hook-dispatch reads
and zero-count reads on inactive or direct allocation rows. -/
theorem allocation_metadata_ledger (w : EnsembleWitness (preprocessing image source target final)) :
    let ch := (WriteEffects.recordChannel (p := SP1Prime)).toRaw
    w.interactionsWith ch = [((slot image source target final 7).table w),((slot image source target final 8).table w),
      ((slot image source target final 16).table w)].flatMap (·.interactionsWith ch) := by
  let ch := (WriteEffects.recordChannel (p := SP1Prime)).toRaw
  have support : selectedSlots source target ch = [7,8,16] := rfl
  simpa only [support,List.flatMap_cons,List.flatMap_nil,List.append_nil] using fresh_slots_ledger w ch record_registered
    (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))

/-- The immutable metadata ledger retains every original supervisor occurrence, both the
fixed outgoing snapshot's read sites and the fresh node table's counted publications. -/
theorem hintNode_ledger (w : EnsembleWitness (preprocessing image source target final)) :
    let ch := (HostHintQueue.nodeChannel (p := SP1Prime)).toRaw
    w.interactionsWith ch = (supervisor w).interactionsWith ch ++
      (((slot image source target final 10).table w).interactionsWith ch ++
       ((slot image source target final 16).table w).interactionsWith ch) := by
  let ch := (HostHintQueue.nodeChannel (p := SP1Prime)).toRaw
  have support : selectedSlots source target ch = [10,16] := rfl
  simpa only [support, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    selected_ledger w ch (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))

/-- Immutable word reads share one physical ledger with both the incoming word inventory
and the actual words published by the dynamically allocating table. Padding is retained. -/
theorem hintWord_ledger (w : EnsembleWitness (preprocessing image source target final)) :
    let ch := (HostHintQueue.wordChannel (p := SP1Prime)).toRaw
    w.interactionsWith ch = (supervisor w).interactionsWith ch ++
      (((slot image source target final 10).table w).interactionsWith ch ++
       ((slot image source target final 18).table w).interactionsWith ch) := by
  let ch := (HostHintQueue.wordChannel (p := SP1Prime)).toRaw
  have support : selectedSlots source target ch = [10,18] := rfl
  simpa only [support, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    selected_ledger w ch (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))

/-- HostCall contains the genuine supervisor's ordered occurrences followed by every
signed packet-row pull, including disabled padding. -/
theorem hostCall_ledger (w : EnsembleWitness (preprocessing image source target final)) :
    w.interactionsWith HostCallChip.channel.toRaw = (supervisor w).interactionsWith HostCallChip.channel.toRaw ++
      ((packetSlot image source target final).table w).interactionsWith HostCallChip.channel.toRaw := by
  let install := appended image source target final
  let ch := (HostCallChip.channel (p := SP1Prime)).toRaw
  have split := install.ledger_at w ch 2 (packetSlot image source target final) rfl
    (silent (of_decide_eq_true rfl)) (silent (of_decide_eq_true rfl))
  have prior := project_ledger (install.project w) ch (fun eq =>
    Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))
  exact split.trans (congrArg (fun l => l ++ _) prior.symm)

/-- The complete raw HostCall ledger balances all original operations and the true eighth receiver. -/
theorem native_packet_balance (w : EnsembleWitness (assembly image source target final))
    (fit : w.InteractionsFit .logUp) (paid : ExternalSourcesOpen w) :
    BalancedInteractions ((supervisor (observed w)).interactionsWith HostCallChip.channel.toRaw ++
      ((packetSlot image source target final).table (observed w)).interactionsWith HostCallChip.channel.toRaw) := by
  let z := packetSlot image source target final
  have reg : HostCallChip.channel.toRaw ∈ (preprocessing image source target final).channels :=
    (preprocessing image source target final).tables_channels _ (z.component_eq ▸ List.getElem_mem z.index.isLt)
      (show HostCallChip.channel.toRaw ∈ WritePacket.component.circuit.channels from List.mem_cons_self)
  have h := observed_effect_balance w fit paid _ reg (of_decide_eq_true rfl)
  change BalancedInteractions ((observed w).interactionsWith HostCallChip.channel.toRaw) at h
  rwa [hostCall_ledger] at h

end SP1Clean.Export.WriteObservationAssembly
