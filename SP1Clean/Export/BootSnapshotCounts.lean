module

public import SP1Clean.Export.BootSnapshotRelease
import SP1Clean.Export.BootSnapshotLedger

/-! # Physical occurrence counts of the outgoing snapshot channels

Both snapshot balances run in the arithmetic circuit. Their occurrence bounds still count
the complete native banks, including zero-weight publications, and every disabled reader row.
The other channels can count the same signed ledger used for their native balance.
-/

public section

open Clean hiding Table

namespace SP1Clean.Export.BootSnapshotRelease
open Circuit Air.Flat Semantics FormalModel Machine BootExecution NativeShard.SpatialReads
attribute [local irreducible] Payload.assembly

/-- One membership publication per native bank row and one or eight requests per reader row. -/
theorem target_occurrences (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) (ram : Bool) :
    (w.interactionsWith (SnapshotMembership.channel ctx true ram)).length =
      (if ram then 8 else 1) * ((targetCheckSlot ctx ram).table w).length + ((targetMemorySlot ctx ram).table w).length := by
  let t := ctx.target.sail.memorySnapshot
  let bank := TraceGen.MixedTargetMemory.targetMembers t ram
  let provider := (targetMemorySlot ctx ram).table w
  have published := bank.membershipPorts_ledger (TraceGen.MixedTargetMemory.targetMembers_fit t ram) provider
    ((targetMemorySlot ctx ram).table_component w)
  rw [target_ledger,List.length_append]
  change _ + (provider.interactionsWith bank.channel.toRaw).length = _
  rw [published,List.length_map]
  simp only [StaticTable.membershipPorts,List.length_map]
  apply congrArg (· + provider.length)
  cases ram with
  | false =>
    change (((targetCheckSlot ctx false).table w).interactionsWith (FinalRegisterValue.membership t).channel.toRaw).length = _
    rw [BootRegisterBalance.reader_ledger t _ ((targetCheckSlot ctx false).table_component w)]
    simp [Table.length]
  | true =>
    change (((targetCheckSlot ctx true).table w).interactionsWith (TraceGen.MixedTargetMemory.targetMembers t true).channel.toRaw).length = _
    rw [BootRamBalance.reader_ledger t _ ((targetCheckSlot ctx true).table_component w)]
    simp [List.length_flatMap,Table.length,Nat.mul_comm]

private theorem register_height (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) :
    ((targetMemorySlot ctx false).table w).length = 32 := by
  have shape := ((targetMemorySlot ctx false).table w).fixed_rows_match
  rw [(targetMemorySlot ctx false).table_component w] at shape
  refine shape.1.trans ?_
  change 2 ^ Nat.clog 2 (ctx.target.sail.memorySnapshot.registerTable (p := SP1Prime)).length = 32
  rw [MemorySnapshot.registerTable_length]
  decide

/-- The two delegated counts use the physical reader and bank heights. The register bank has
32 rows and the RAM bank contributes every interval, including zero-weight publications. -/
@[expose] def snapshotCount (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx)) (name : String) : Nat :=
  if name = SnapshotMembership.name true false then ((targetCheckSlot ctx false).table w).length + 32
  else 8 * ((targetCheckSlot ctx true).table w).length + ((targetMemorySlot ctx true).table w).length

/-- A packed release register reader fits the field at its public allocation of 32 rows. -/
theorem register_count_fits (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx))
    (room : ((targetCheckSlot ctx false).table w).length ≤ 32) :
    (Balance.logUp (F := SP1Field)).fits (snapshotCount ctx w (SnapshotMembership.name true false)) = true := by
  change decide (((targetCheckSlot ctx false).table w).length + 32 < SP1Prime) = true
  exact decide_eq_true (lt_of_le_of_lt (Nat.add_le_add_right room 32) (by decide))

/-- On arbitrary physical witnesses the specialized counts equal the sizes of the complete
ledgers, before checking any local constraints or balances. -/
theorem snapshotCount_exact (ctx : InstalledAssembly.Context) (w : EnsembleWitness (Payload.assembly ctx))
    (ch : RawChannel SP1Field) (member : ch ∈ (Payload.assembly ctx).channels) (delegated : remaining ch.name = false) :
    snapshotCount ctx w ch.name = (w.interactionsWith ch).length := by
  have identify (r : Bool) (same : ch.name = SnapshotMembership.name true r) :
      ch = SnapshotMembership.channel ctx true r :=
    List.inj_on_of_nodup_map (Payload.assembly ctx).unique_channel_names member (target_channel_registered ctx r)
      (same.trans (SnapshotMembership.channel_name ctx true r).symm)
  by_cases reg : ch.name = SnapshotMembership.name true false
  · rw [snapshotCount,ite_eq_left reg,identify false reg,target_occurrences,register_height]
    simp
  · have mem : ch.name = SnapshotMembership.name true true := by
      simpa [remaining,BootRegisterBalance.remaining,reg] using delegated
    rw [snapshotCount,ite_eq_right reg,identify true mem,target_occurrences]
    rfl

/-- Check the header and the residual predicates. Each native balance pays its own
occurrence bound and the two arithmetic balances use the physical snapshot dimensions. -/
@[expose] def checkRows (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target))) (tables : String → Bool) : Bool :=
  let ctx := context c hs target
  checkHeader c hs target w && (Payload.description ctx).checkSelectedWithCounts w tables remaining
    (snapshotCount ctx w) (snapshotCount_exact ctx w)

/-- The specialized checker preserves the native verdict on every physical submission. -/
theorem checkRows_eq (c : BootClaim) (hs : List Bytes) (target : ExecutionSnapshot)
    (w : EnsembleWitness (Payload.assembly (context c hs target))) (tables : String → Bool) :
    checkRows c hs target w tables = checkRowsSelected c hs target w tables remaining := by
  let ctx := context c hs target
  let d := Payload.description ctx
  apply congrArg (checkHeader c hs target w && ·)
  exact Bool.eq_iff_iff.mpr ((d.checkSelectedWithCounts_iff w tables remaining _
    (snapshotCount_exact ctx w)).trans (d.checkSelected_iff w tables remaining).symm)

end SP1Clean.Export.BootSnapshotRelease
