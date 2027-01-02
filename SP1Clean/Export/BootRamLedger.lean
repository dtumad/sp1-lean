module

public import SP1Clean.Export.BootRamPublications
public import ToClean.Air.MembershipReplacement

/-! # Sparse outgoing RAM publications in a native boot opening

The endpoint supplies changed words over the public image. Reconstruct the installed
RAM table from its signed publications after checking each funded interval against that
opening. The bounded Clean assertion recognizes the same ledgers at its public capacities.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootRamLedger
open Circuit Air.Flat Semantics FormalModel
/-- Tagged interval and signed field multiplicity as stored in the boot opening. -/
abbrev Port := PrivateRamPort.Port SP1Field

attribute [local irreducible] MemorySnapshot.applyPatch NativeShard.SpatialReads.Payload.assembly

/-- Reject any funded message with an ineligible tag, malformed fields, or a false interval. -/
@[expose] def check (s : MemorySnapshot) (edits : List (MemLoc × BitVec 64)) (ps : List Port) : Bool :=
  ps.all fun (e,w) => PrivateFinalMemory.checkRamPort s edits e w

theorem check_iff (s : MemorySnapshot) (edits : List (MemLoc × BitVec 64)) (ps : List Port) :
    check s edits ps = true ↔ ∀ e ∈ ps, e.2 ≠ 0 → e.1.eligible = 1 ∧
      (TraceGen.MixedTargetMemory.targetMembers (s.applyPatch edits) true).Spec e.1.payload := by
  simp only [check,List.all_eq_true,PrivateFinalMemory.checkRamPort,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,PrivateFinalMemory.checkRamRow_iff]
  apply forall_congr'
  rintro ⟨e,w⟩
  apply forall_congr'
  intro _
  exact or_iff_not_imp_left

private theorem memory (c : BootClaim) (o : BootClaim.TargetOpening) :
    (o.snapshot c).sail.memorySnapshot.memory = (c.image.memorySnapshot.applyPatch o.entries).memory := by
  simp only [BootClaim.TargetOpening.snapshot,SailSnapshot.memorySnapshot]

private theorem endpoint_check (c : BootClaim) (o : BootClaim.TargetOpening) (ps : List Port) :
    check c.image.memorySnapshot o.entries ps = true ↔ ∀ e ∈ ps, e.2 ≠ 0 → e.1.eligible = 1 ∧
      (TraceGen.MixedTargetMemory.targetMembers (o.snapshot c).sail.memorySnapshot true).Spec e.1.payload := by
  simp only [check_iff,TraceGen.MixedTargetMemory.targetMembers,memory]

/-- Materialize the native provider when its sparse RAM publications have already been authenticated. -/
@[expose] def restore (c : BootClaim) (o : BootClaim.TargetOpening) (ps : List Port)
    (ok : check c.image.memorySnapshot o.entries ps = true) (data : ProverData SP1Field) : Table SP1Field :=
  let target := (o.snapshot c).sail.memorySnapshot
  (TraceGen.MixedTargetMemory.targetMembers target true).realizeMembership
    (TraceGen.MixedTargetMemory.targetMembers_fit target true) ps (by exact (endpoint_check c o ps).mp ok) data

/-- The authenticated ports construct a constrained native provider at the target component. -/
theorem restore_checked (c : BootClaim) (o : BootClaim.TargetOpening) (ps : List Port)
    (ok : check c.image.memorySnapshot o.entries ps = true) (data : ProverData SP1Field) :
    let t := TraceGen.MixedTargetMemory.targetMembers (o.snapshot c).sail.memorySnapshot true
    let physical := restore c o ps ok data
    physical.component = t.component (TraceGen.MixedTargetMemory.targetMembers_fit _ true) ∧ physical.Constraints :=
  ⟨rfl, ((TraceGen.MixedTargetMemory.targetMembers (o.snapshot c).sail.memorySnapshot true).weightedMembership_checked
    (TraceGen.MixedTargetMemory.targetMembers_fit _ true) ps (by exact (endpoint_check c o ps).mp ok) data).1⟩

/-- Restoring a sparse bank preserves the signed total of each complete tagged interval,
including when the submitted ports split or cancel a multiplicity. -/
theorem restore_balance (c : BootClaim) (o : BootClaim.TargetOpening) (ps : List Port)
    (ok : check c.image.memorySnapshot o.entries ps = true) (data : ProverData SP1Field) (key : Array SP1Field) :
    let ch := (TraceGen.MixedTargetMemory.targetMembers (o.snapshot c).sail.memorySnapshot true).channel
    balanceOf ((restore c o ps ok data).interactionsWith ch.toRaw) key =
      balanceOf (ps.map fun e => ch.pushedIfValue e.2 e.1) key := by
  let t := TraceGen.MixedTargetMemory.targetMembers (o.snapshot c).sail.memorySnapshot true
  exact (t.weightedMembership_checked (TraceGen.MixedTargetMemory.targetMembers_fit _ true)
    ps (by exact (endpoint_check c o ps).mp ok) data).2.2.2 key

/-- Check a raw ledger and restore the provider at its installed height and in its fixed row order. -/
@[expose] def restore? (c : BootClaim) (o : BootClaim.TargetOpening) (ps : List Port) (data : ProverData SP1Field) : Option (Table SP1Field) :=
  if ok : check c.image.memorySnapshot o.entries ps = true then some (restore c o ps ok data) else none

theorem restore?_isSome (c : BootClaim) (o : BootClaim.TargetOpening) (ps : List Port) (data : ProverData SP1Field) :
    (restore? c o ps data).isSome = check c.image.memorySnapshot o.entries ps := by
  unfold restore?
  split <;> simp_all

/-- Compiling a boot opening retains each nonzero slot-97 occurrence with its original signed count. -/
@[expose] def ofWitness {c : BootClaim} (w : BootExecution.OpenedWitness c) : List Port :=
  StaticTable.fundedMembershipPorts MemoryIntervalRow (BootRamPublications.table w.native)

/-- On every accepted native witness the sparse decoder replaces the actual slot-97 table,
including all physical height and all-channel balance obligations for the enclosing ensemble. -/
theorem ofWitness_checked {c : BootClaim} (w : BootExecution.OpenedWitness c) (checked : w.native.check = true)
    (data : ProverData SP1Field) : ∃ t, restore? c w.endpoint (ofWitness w) data = some t ∧
      (BootRamPublications.table w.native).Replacement t := by
  let ctx := BootExecution.context c w.hints w.native.target
  let slot := BootExecution.targetMemorySlot ctx true
  let physical := BootRamPublications.table w.native
  let t := TraceGen.MixedTargetMemory.targetMembers w.native.target.sail.memorySnapshot true
  have bound := TraceGen.MixedTargetMemory.targetMembers_fit w.native.target.sail.memorySnapshot true
  have same : physical.component = t.component bound := slot.table_component w.rows
  have native := (NativeShard.SpatialReads.Payload.checkExecution_iff ctx w.rows w.events).mp
    (Bool.and_eq_true_iff.mp checked).2
  have valid := t.membershipPorts_checked bound physical same (slot.table_constraints w.rows native.2.1)
  have funded : ∀ e ∈ ofWitness w, e.2 ≠ 0 → e.1.eligible = 1 ∧ t.Spec e.1.payload := by
    intro e he
    exact valid e (List.mem_of_mem_filter he)
  have ok := (endpoint_check c w.endpoint (ofWitness w)).mpr funded
  refine ⟨t.realizeMembership bound _ funded data,?_,?_⟩
  · unfold restore?
    exact dite_eq_left ok
  exact t.realizeMembership_replacement bound physical same _ funded
    (t.fundedMembershipPorts_balance bound physical same) data

/-- At a canonical opening the public arithmetic assertion admits precisely the ledgers
that restore the native RAM provider and fit the distinct-interval allocation. -/
theorem circuit_iff (c : BootClaim) (o : BootClaim.TargetOpening) {n k m : Nat} {slots}
    (opened : c.image.memorySnapshot.openPatch? (o.snapshot c).sail.memorySnapshot n = some slots)
    (ps : ProvableVector PrivateRamPort.Port m SP1Field) (data : ProverData SP1Field) :
    (∃ bank : PrivateRamBatch.Input c.image.memorySnapshot n k SP1Field,
      bank.1.1 = slots.map FinalMemoryChange.encodeSlot ∧
      (PrivateRamPublications.circuit c.image.memorySnapshot n k m).Spec (bank,ps)) ↔
      (PrivateRamPublications.requests ps).length ≤ k ∧ (restore? c o ps.toList data).isSome = true := by
  rw [PrivateRamPublications.language_iff _ _ opened,restore?_isSome,endpoint_check]
  apply and_congr_right
  intro _
  rfl

/-- Open a sparse ledger at a fixed port capacity. The caller's capacity check rules out truncation. -/
@[expose] def pack (m : Nat) (ps : List Port) : ProvableVector PrivateRamPort.Port m SP1Field :=
  Vector.ofFn fun i => ps[i.val]?.getD (0,0)

theorem pack_list {m : Nat} (ps : List Port) (fits : ps.length ≤ m) :
    (pack m ps).toList = ps ++ List.replicate (m - ps.length) (0,0) := by
  apply List.ext_getElem
  · simp only [Vector.length_toList,List.length_append,List.length_replicate]; omega
  · intro i _ _
    by_cases used : i < ps.length <;> simp [pack,List.getElem_append,used]

/-- Filling spare slots with zero-weight messages preserves the exact native check. -/
theorem check_pack (s : MemorySnapshot) (edits : List (MemLoc × BitVec 64)) {m : Nat} (ps : List Port) (fits : ps.length ≤ m) :
    check s edits (pack m ps).toList = check s edits ps := by
  rw [pack_list ps fits]
  simp [check,PrivateFinalMemory.checkRamPort]

/-- The boot decoder and the public-capacity RAM assertion check eligibility of the same signed messages. -/
theorem check_funded_iff (c : BootClaim) (o : BootClaim.TargetOpening) {m : Nat} (ps : List Port) (fits : ps.length ≤ m) :
    check c.image.memorySnapshot o.entries ps = true ↔
      PrivateRamPublications.Funded (o.snapshot c).sail.memorySnapshot (pack m ps) := by
  rw [← check_pack _ _ ps fits,endpoint_check]
  rfl

end SP1Clean.Export.BootRamLedger
