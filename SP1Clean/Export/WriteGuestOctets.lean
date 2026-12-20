module

import SP1Clean.Export.WriteGuardedHandoffs
public import SP1Clean.Export.WriteDirectLanes
public import SP1Clean.Export.WriteObservationReads
import SP1Clean.Proofs.Operations.WriteOctetRows
import SP1Clean.Soundness.WriteBufferCoverage

/-! # Selected guest octets from the original physical Memory suppliers -/

public section

open Clean

namespace SP1Clean.Export.WriteObservationAssembly
open Circuit Air.Flat Semantics Soundness WriteEffects WriteSourceRegistry
attribute [local instance 2000] FiniteField.instDecidableEq
variable {image : ProgramImage} {source target : ExecutionSnapshot} {final : HostHintQueue.State SP1Field}
attribute [local irreducible] base withSources preprocessing

/-- Each enabled placement word has the exact key, clock and little-endian byte extraction
of the aligned RAM word pulled by the active buffer row. -/
theorem guest_octet_receipt (w : EnsembleWitness (assembly image source target final)) (ok : w.Constraints)
    (wordPaid : (observed w).BalancedChannel WriteBuffer.wordChannel.toRaw)
    (octetsPaid : (observed w).BalancedChannel octetsChannel.toRaw)
    (g : WriteEffects.Group SP1Field) (mem : g ∈ allocationGroups (observed w)) :
    ∃ s : WriteBuffer.Step SP1Field, s.Valid ∧
      ReadReceipt w s.read ∧
      s.read.key = g.octets.key ∧ s.read.clock = g.octets.clock ∧
      ∀ i : Fin 8, g.octets.bytes[i].val < 256 ∧
        BitVec.ofNat 8 g.octets.bytes[i].val = s.read.value.toBitVec64.extractLsb' (8 * i.val) 8 := by
  let seen := observed w
  let b : TableSlot (preprocessing image source target final).tables WriteBuffer.wordComponent := slot image source target final 4
  let d := slot image source target final 6
  let p := slot image source target final 9
  have checked := (observed_constraints w).mp ok
  have buf := guarded_table_facts (I := WriteBuffer.Step) (t := b.table seen) (P := WriteBuffer.Step.Valid) (by
    intro row m
    have c := b.table_constraints seen checked row m
    rw [b.table_component seen] at c
    exact WriteBuffer.wordInput_valid _ c)
  have decoded (row) (present : row ∈ (d.table seen).table) :=
    decoder_valid_at ((d.table seen).environment row) (by
      have c := d.table_constraints seen checked row present
      rwa [d.table_component seen] at c)
  have dec := guarded_table_facts (I := WordRow) (t := d.table seen) (P := WordRow.Valid) (by
    intro row present
    exact ⟨(decoded row present).1,fun active => ((decoded row present).2 active).1⟩)
  have grp := guarded_table_facts (I := WriteEffects.Group) (t := p.table seen) (P := WriteEffects.Group.Valid) (by
    intro row m
    have c := p.table_constraints seen checked row m
    rw [p.table_component seen] at c
    have facts := guarded_group_valid (varFromOffset (ProvablePair WriteEffects.Group field) 0) _ _ ((Component.constraintsHold_iff _).mp c)
    rwa [eval_varFromOffset_valueFromOffset] at facts)
  have regW : (WriteBuffer.wordChannel (p := SP1Prime)).toRaw ∈ channels := List.mem_of_getElem? (i := 5) rfl
  have regO : (octetsChannel (p := SP1Prime)).toRaw ∈ channels := List.mem_of_getElem? (i := 7) rfl
  have words := guarded_slots_perm WriteBuffer.wordChannel seen 4 6 regW
    (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))
    rfl WriteBuffer.Step.read WordRow.read WriteBuffer.word_forward_at decoder_word_at buf.1 dec.1
    wordPaid
  have octets := guarded_output_perm octetsChannel seen 6 9 regO
    (fun eq => Bool.noConfusion (congrArg (fun c => c.name == "sp1.native.write_readback") eq))
    rfl WordRow.octets WriteEffects.Group.octets physicalOctets decoder_octets_at
    (fun row present on => ((decoded row present).2 on).2) group_octets_at dec.1 grp.1
    octetsPaid
  obtain ⟨r,mr,equal⟩ := List.mem_map.mp (octets.mem_iff.mpr (List.mem_map_of_mem mem))
  obtain ⟨s,ms,same⟩ := List.mem_map.mp (words.mem_iff.mpr (List.mem_map_of_mem mr))
  have probe : WriteProbe.readChannel.pulledValue s.read ∈ seen.interactionsWith WriteProbe.readChannel.toRaw := by
    apply b.table_interactions_subset
    obtain ⟨x,kept,rfl⟩ := List.mem_map.mp ms
    obtain ⟨present,on⟩ := List.mem_filter.mp kept
    obtain ⟨row,m,rfl⟩ := List.mem_map.mp present
    apply List.mem_flatMap.mpr
    refine ⟨row,m,?_⟩
    change _ ∈ (b.table seen).component.operations.interactionValuesWith WriteProbe.readChannel.toRaw _
    rw [b.table_component seen,WriteBuffer.word_read_at]
    apply List.mem_singleton.mpr
    let input := valueFromOffset (ProvablePair WriteBuffer.Step field) 0 ((b.table seen).environment row)
    change WriteProbe.readChannel.pulledValue input.1.read = WriteProbe.readChannel.pulledIfValue input.2 input.1.read
    have active : input.2 = 1 := of_decide_eq_true on
    rw [active]; rfl
  have regR : (WriteProbe.readChannel (p := SP1Prime)).toRaw ∈ channels := List.mem_of_getElem? (i := 1) rfl
  have sourceRead : ReadReceipt w s.read := by
    rw [ReadReceipt,← observed_ledger w _ (protocol_installed image source target final _ regR) (of_decide_eq_true rfl)]
    exact probe
  refine ⟨s,buf.2 s ms,sourceRead,?_,?_,?_⟩
  · rw [same,← equal]; rfl
  · rw [same,← equal]; rfl
  · rw [same,← equal]
    exact dec.2 r mr

/-- Each enabled placement word has the exact key, clock and little-endian byte extraction
of the issued word read, with both handoffs funded by the native verifier. -/
theorem native_guest_octets (w : EnsembleWitness (assembly image source target final)) (ok : w.Constraints)
    (fit : w.InteractionsFit .logUp) (raw : ExternalSourcesOpen w)
    (g : WriteEffects.Group SP1Field) (mem : g ∈ allocationGroups (observed w)) :
    ∃ s : WriteBuffer.Step SP1Field, s.Valid ∧
      ReadReceipt w s.read ∧
      s.read.key = g.octets.key ∧ s.read.clock = g.octets.clock ∧
      ∀ i : Fin 8, g.octets.bytes[i].val < 256 ∧
        BitVec.ofNat 8 g.octets.bytes[i].val = s.read.value.toBitVec64.extractLsb' (8 * i.val) 8 := by
  apply guest_octet_receipt w ok _ _ g mem
  · exact observed_effect_balance w fit raw _ (protocol_installed image source target final _ (List.mem_of_getElem? (i := 5) rfl)) (of_decide_eq_true rfl)
  · exact observed_effect_balance w fit raw _ (protocol_installed image source target final _ (List.mem_of_getElem? (i := 7) rfl)) (of_decide_eq_true rfl)

end SP1Clean.Export.WriteObservationAssembly
