module

public import SP1Clean.Export.PrivateRamPublications
public import SP1Clean.Export.BootHintSource
public import ToClean.Air.MembershipReplacement

/-! # Bind the target RAM checker to the physical boot ledger

Slot 97 is Clean's tagged membership provider. Its physical rows consist of the entire
interval, an eligibility tag and a multiplicity. Read those cells in their original order
and gate the weight by the same physical occupancy flag used by the ensemble.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootRamPublications
open Circuit Air.Flat Semantics PrivateRamPublications

/-- The native slot encoding reserves all flags first and then each complete provider row. -/
abbrev Block (m : Nat) := ProvablePair (fields m) (ProvableVector PrivateRamPort.Port m)

/-- Row cells and a shared interval certificate are private. -/
abbrev Input (s : MemorySnapshot) (n k m : Nat) := ProvablePair (PrivateRamBatch.Input s n k) (Block m)

/-- Each slot contributes its exact tagged payload and occupancy times its original field weight. -/
@[expose] def ports {R : Type} [Mul R] {m : Nat} (b : Block m R) : ProvableVector PrivateRamPort.Port m R :=
  Vector.ofFn fun i => (b.2[i.val].1,b.1[i.val]*b.2[i.val].2)

private theorem eval_ports {m : Nat} (env : Environment SP1Field) (b : Var (Block m) SP1Field) :
    eval env (ports b) = ports (eval env b) := by
  apply Vector.ext
  intro i hi
  rw [← getElem_eval_vector (α := PrivateRamPort.Port)]
  simp only [ports,Vector.getElem_ofFn,circuit_norm]
  rw [← getElem_eval_vector (α := PrivateRamPort.Port)]
  simp only [circuit_norm]

/-- The prefix mask and all funded rows are checked on the same fixed-capacity physical block. -/
@[expose] def circuit (s : MemorySnapshot) (n k m : Nat) : FormalAssertion SP1Field (Input s n k m) :=
  ((Gadgets.PrefixMask.circuit m).contramap (J := Input s n k m) (fun x => x.2.1) (fun x => x.2.1)
    (fun _ _ => by simp only [circuit_norm])).conjunction
    ((PrivateRamPublications.circuit s n k m).contramap (J := Input s n k m)
      (fun x => (x.1,ports x.2)) (fun x => (x.1,ports x.2))
      (fun env x => by simpa only [circuit_norm] using congrArg (fun r => (eval env x.1,r)) (eval_ports env x.2)))

theorem assumptions (s : MemorySnapshot) {n k m : Nat} (x : Input s n k m SP1Field) : (circuit s n k m).Assumptions x :=
  ⟨trivial,PrivateRamPublications.assumptions s _⟩

/-- Prefix validity, the exact dictionary bound and native membership fully characterize
the block at a canonical memory opening. -/
theorem language_iff (s t : MemorySnapshot) {n k m : Nat} {slots} (opened : s.openPatch? t n = some slots)
    (b : Block m SP1Field) :
    (∃ bank : PrivateRamBatch.Input s n k SP1Field, bank.1.1 = slots.map FinalMemoryChange.encodeSlot ∧
      (circuit s n k m).Spec (bank,b)) ↔ (Gadgets.PrefixMask.circuit m).Spec b.1 ∧
      (requests (ports b)).length ≤ k ∧ Funded t (ports b) := by
  rw [← PrivateRamPublications.language_iff s t opened]
  constructor
  · rintro ⟨bank,fields,mask,valid⟩
    exact ⟨mask,bank,fields,valid⟩
  · rintro ⟨mask,bank,fields,valid⟩
    exact ⟨bank,fields,mask,valid⟩

/-- The table selected by the proved native assembly index, for any complete boot witness. -/
@[expose] def table {c : FormalModel.BootClaim} (w : BootExecution.Witness c) :=
  (BootExecution.targetMemorySlot (BootExecution.context c w.hints w.target) true).table w.rows

/-- Extract native flags and all eleven cells per row, with public-capacity padding. -/
@[expose] def block {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (m : Nat) : Block m SP1Field :=
  let physical := table w
  (Vector.ofFn (fun i => if i.val < physical.length then 1 else 0),StaticTable.packMembershipPorts MemoryIntervalRow m physical)

/-- The public-capacity block of tagged openings is byte-for-byte the native encoding,
including all private count fields, flags and padding. -/
theorem block_cells {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (m : Nat) :
    (toElements (M := Block m) (block w m)).toList =
      (toElements (SlotEnsemble.encoded (table w) m)).toList := by
  let b := block w m
  let raw := SlotEnsemble.encoded (table w) m
  have flags : b.1 = raw.1 := by simp [b,raw,block,SlotEnsemble.encoded,TableSlots.pack,SlotEnsemble.contents]
  have grouped : ((b.2.map (toElements (M := PrivateRamPort.Port))).toArray.map Vector.toArray) =
      (raw.2.map (toElements (M := fields (table w).component.width))).toArray.map Vector.toArray := by
    apply Array.ext
    · simp
    · intro i hi _
      have room : i < m := by simpa using hi
      simp only [Array.getElem_map,Vector.getElem_toArray,Vector.getElem_map,ProvableType.toElements_fields]
      let slot := BootExecution.targetMemorySlot (BootExecution.context c w.hints w.target) true
      exact (TraceGen.MixedTargetMemory.targetMembers w.target.sail.memorySnapshot true).packMembershipPorts_cells
        (TraceGen.MixedTargetMemory.targetMembers_fit _ true) (table w) (slot.table_component w.rows) ⟨i,room⟩
  change (b.1.append (b.2.map (toElements (M := PrivateRamPort.Port))).flatten).toList =
    (raw.1.append (raw.2.map (toElements (M := fields (table w).component.width))).flatten).toList
  simp only [Vector.append_eq_hAppend,Vector.toList_append,flags]
  exact congrArg (raw.1.toList ++ ·) (congrArg (fun a : Array (Array SP1Field) => a.flatten.toList) grouped)

/-- Apply the verifier to the original physical cells inside a larger field assignment.
The offset and both capacities are fixed in setup. Reject truncated assignments at setup. -/
@[expose] def onAssignment? (s : MemorySnapshot) (n k m off width : Nat) :
    Option (FormalAssertion SP1Field (ProvablePair (PrivateRamBatch.Input s n k) (fields width))) :=
  if off + size (Block m) ≤ width then
    let wires := varFromOffset (F := SP1Field) (Block m) off
    some ((circuit s n k m).contramap
      (fun x => (x.1,SlotEnsemble.rebind (I := Block m) wires x.2))
      (fun x => (x.1,eval (Environment.fromArray x.2.toArray (.empty _)) wires))
      (fun env x => by
        simpa only [circuit_norm,Prod.mk.injEq,true_and] using SlotEnsemble.eval_rebind (I := Block m) env wires x.2))
  else none

private theorem onAssignment_spec (s : MemorySnapshot) {n k m off width : Nat} {a}
    (built : onAssignment? s n k m off width = some a) (x : ProvablePair (PrivateRamBatch.Input s n k) (fields width) SP1Field) :
    a.Spec x ↔ (circuit s n k m).Spec (x.1,valueFromOffset (Block m) off (Environment.fromArray x.2.toArray (.empty _))) := by
  unfold onAssignment? at built
  split at built
  · cases Option.some.inj built
    change (circuit s n k m).Spec (_,eval _ (varFromOffset (Block m) off)) ↔ _
    rw [eval_varFromOffset_valueFromOffset]
  · contradiction

/-- Reading slot 97 from the full 130-table witness, at its installed offset, yields
exactly the same physical flags, tagged rows and signed counts as native extraction. -/
theorem read_assignment {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (caps : Vector Nat 130)
    {b : SlotEnsemble.Block SP1Field}
    (atBlock : (SlotEnsemble.blocks (NativeShard.SpatialReads.Payload.assembly (BootExecution.context c w.hints w.target))
      (BootExecution.capacities _ caps))[97]? = some b) :
    valueFromOffset (Block caps[97]) b.offset (Environment.fromArray
      (SlotEnsemble.assignment w.rows (BootExecution.capacities _ caps)) (.empty SP1Field)) = block w caps[97] := by
  let ctx := BootExecution.context c w.hints w.target
  let slot := BootExecution.targetMemorySlot ctx true
  let hs := BootExecution.capacities ctx caps
  have j : slot.index.val = 97 := rfl
  have inRange : 97 < w.rows.tables.length := by rw [← w.rows.same_length,← j]; exact slot.index.isLt
  have capRange : 97 < hs.toList.length := by simp only [Vector.length_toList]; rw [← j]; exact slot.index.isLt
  have ix : 97 < (w.rows.tables.zip hs.toList).length := by rw [List.length_zip]; exact lt_min inRange capRange
  have native : (w.rows.tables.zip hs.toList)[97]? = some (table w,caps[97]) := by
    rw [List.getElem?_eq_getElem ix,List.getElem_zip]
    rfl
  have packed := SlotEnsemble.reads_assignment_block w.rows hs atBlock native
  rw [← block_cells w caps[97]] at packed
  exact (eval_varFromOffset_valueFromOffset ..).symm.trans (EnsembleWiring.eval_input (block w caps[97]) packed)

private theorem ports_block {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (m : Nat) :
    ports (block w m) = StaticTable.packMembershipPorts MemoryIntervalRow m (table w) := by
  apply Vector.ext
  intro i hi
  have len : (StaticTable.membershipPorts MemoryIntervalRow (table w)).length = (table w).length := by
    simp [StaticTable.membershipPorts,Table.length]
  simp only [ports,block,Vector.getElem_ofFn]
  by_cases present : i < (table w).length
  · simp [present]
  · have off : ¬ i < (StaticTable.membershipPorts MemoryIntervalRow (table w)).length := by rwa [len]
    simp [present,StaticTable.packMembershipPorts,List.getElem?_eq_none (by omega : (StaticTable.membershipPorts MemoryIntervalRow (table w)).length ≤ i)]

/-- Every checked native boot table gives a valid physical block; every tagged message
has precisely the same signed balance as the original slot-97 channel. -/
theorem block_checked {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (ok : w.check = true)
    {m : Nat} (fit : (table w).length ≤ m) :
    (Gadgets.PrefixMask.circuit m).Spec (block w m).1 ∧ Funded w.target.sail.memorySnapshot (ports (block w m)) ∧
      ∀ key, let ch := (TraceGen.MixedTargetMemory.targetMembers w.target.sail.memorySnapshot true).channel
        balanceOf ((ports (block w m)).toList.map fun e => ch.pushedIfValue e.2 e.1) key =
          balanceOf ((table w).interactionsWith ch.toRaw) key := by
  let ctx := BootExecution.context c w.hints w.target
  let slot := BootExecution.targetMemorySlot ctx true
  have native := (NativeShard.SpatialReads.Payload.checkExecution_iff ctx w.rows w.events).mp (Bool.and_eq_true_iff.mp ok).2
  have ready := (TraceGen.MixedTargetMemory.targetMembers w.target.sail.memorySnapshot true).packMembershipPorts_checked
    (TraceGen.MixedTargetMemory.targetMembers_fit _ true) (table w) (slot.table_component w.rows)
    (slot.table_constraints w.rows native.2.1) fit
  rw [ports_block]
  exact ⟨⟨(table w).length,fit,fun _ => Vector.getElem_ofFn ..⟩,ready⟩

/-- Build the arithmetic certificate directly from the installed boot witness and its physical rows. -/
@[expose] def populate {c : FormalModel.BootClaim} (w : BootExecution.Witness c) {n : Nat}
    (slots : Vector (Option (MemLoc × BitVec 64)) n) (k m : Nat) : Input c.image.memorySnapshot n k m SP1Field :=
  let b := block w m
  (PrivateRamPublications.populate c.image.memorySnapshot w.target.sail.memorySnapshot slots (ports b) k,b)

/-- All fitting native boot witnesses populate the physical arithmetic checker; the dictionary
bound may always be chosen equal to the physical capacity. -/
theorem complete {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (ok : w.check = true) {n k m : Nat} {slots}
    (opened : c.image.memorySnapshot.openPatch? w.target.sail.memorySnapshot n = some slots)
    (fit : (table w).length ≤ m) (room : (requests (ports (block w m))).length ≤ k) :
    (circuit c.image.memorySnapshot n k m).Spec (populate w slots k m) := by
  obtain ⟨mask,funded,_⟩ := block_checked w ok fit
  exact ⟨mask,PrivateRamPublications.complete _ _ opened _ funded room⟩

/-- Apply the physical assertion directly to the full field vector produced by the boot
compiler. Both allocation bounds are public, and the RAM offset comes from the installed layout. -/
theorem onAssignment_complete {c : FormalModel.BootClaim} (w : BootExecution.Witness c) (ok : w.check = true)
    (caps : Vector Nat 130) {n k : Nat} {slots}
    (opened : c.image.memorySnapshot.openPatch? w.target.sail.memorySnapshot n = some slots)
    (fit : (table w).length ≤ caps[97]) (room : (requests (ports (block w caps[97]))).length ≤ k)
    {b : SlotEnsemble.Block SP1Field}
    (atBlock : (SlotEnsemble.blocks (NativeShard.SpatialReads.Payload.assembly (BootExecution.context c w.hints w.target))
      (BootExecution.capacities _ caps))[97]? = some b) {a}
    (built : onAssignment? c.image.memorySnapshot n k caps[97] b.offset
      (SlotEnsemble.width (NativeShard.SpatialReads.Payload.assembly (BootExecution.context c w.hints w.target))
        (BootExecution.capacities _ caps)) = some a) :
    a.Spec ((populate w slots k caps[97]).1,
      ⟨SlotEnsemble.assignment w.rows (BootExecution.capacities _ caps),SlotEnsemble.assignment_size ..⟩) := by
  apply (onAssignment_spec _ built _).mpr
  rw [read_assignment w caps atBlock]
  exact complete w ok opened fit room

/-- Realize the original native bank for the RAM snapshot actually decoded from these raw
word slots. Eligibility and membership for every deposit follow from the arithmetic checker. -/
@[expose] def realize (s : MemorySnapshot) {n k m : Nat} (x : Input s n k m SP1Field) (ok : (circuit s n k m).Spec x)
    (data : ProverData SP1Field) : Table SP1Field :=
  let target := s.applyPatch (x.1.1.1.toList.filterMap FinalMemoryChange.decodeSlot)
  let t := TraceGen.MixedTargetMemory.targetMembers target true
  let es := (ports x.2).toList
  t.realizeMembership (TraceGen.MixedTargetMemory.targetMembers_fit _ true) es (fun e mem paid => by
    have valid := PrivateRamPublications.sound s (x := (x.1,ports x.2)) ok.2 e mem
    simp only [PrivateFinalMemory.checkRamPort,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,PrivateFinalMemory.checkRamRow_iff] at valid
    exact valid.resolve_left paid) data

/-- Every accepted block reconstructs a checked native table with the exact installed component,
original padded height, and the same signed balance at every complete tagged message. -/
theorem realize_checked (s : MemorySnapshot) {n k m : Nat} (x : Input s n k m SP1Field) (ok : (circuit s n k m).Spec x)
    (data : ProverData SP1Field) :
    let target := s.applyPatch (x.1.1.1.toList.filterMap FinalMemoryChange.decodeSlot)
    let t := TraceGen.MixedTargetMemory.targetMembers target true
    let physical := realize s x ok data
    physical.component = t.component (TraceGen.MixedTargetMemory.targetMembers_fit _ true) ∧ physical.length = t.height ∧
      physical.Constraints ∧ physical.Guarantees ∧ (physical.interactionsWith t.channel.toRaw).length = t.height ∧
      ∀ key, balanceOf (physical.interactionsWith t.channel.toRaw) key =
        balanceOf ((ports x.2).toList.map fun e => t.channel.pushedIfValue e.2 e.1) key := by
  intro target t physical
  have shape : physical.component = t.component (TraceGen.MixedTargetMemory.targetMembers_fit _ true) := rfl
  have fixed := physical.fixed_rows_match
  rw [shape] at fixed
  refine ⟨shape,fixed.1,?_⟩
  apply t.weightedMembership_checked

end SP1Clean.Export.BootRamPublications
