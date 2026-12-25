/-
Authors: Devon Tuma
-/
module

public import BootTables.Streams
public import BootTables.ProviderInput
public import ToClean.Air.PackedRead

/-! # Stream metadata and ranked blocks from the same advice

An omitted live tag is always an error, even if the messages present on both
sides balance. Both occupied padding and zero counts remain visible in the
physical rows. The block channel uses public lengths for all three ranges.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Streams
open Air.Flat Circuit Gadgets Semantics FormalModel BootExecution WriteEffects
attribute [local instance 2000] FiniteField.instDecidableEq

variable {m : Nat} {cap : AdviceCapacity} (c : BootClaim)
  (x : Advice cap c.publicInputs.replies.length SP1Field) (p : ProviderInput m)

/-- Check all occupied metadata entries, regardless of their demand. -/
def checkMetadata : Bool :=
  let bank := BootStreamRows.entries c x
  let entry := BootStreamCells.entry bank
  decide ((entry m).eligible = 0) &&
    PackedRows.checkPadding p.mask (Vector.ofFn fun i => (entry i.val).eligible) &&
    StaticTable.checkWiring p.mask (fun i => entry i.val) p.rows

theorem metadata_iff :
    checkMetadata c x p = true ↔ BootStreamCells.Installed c x m p.mask.toList p.rows := by
  simp only [checkMetadata, Bool.and_eq_true, decide_eq_true_eq, PackedRows.checkPadding_iff,
    StaticTable.checkWiring_iff, BootStreamCells.Installed, BootStreamCells.Valid]
  constructor
  · rintro ⟨ok, cs, wired⟩
    exact ⟨_, cs, rfl, ok, wired⟩
  · rintro ⟨mask, cs, bits, ok, wired⟩
    have eq := Vector.toList_inj.mp bits
    subst mask
    exact ⟨ok, cs, wired⟩

/-- Pack the exact candidate prefix. Oversize streams still fail the first-omitted check. -/
private def blocks (m : Nat) : PackedRows.Bank StreamBlock m SP1Field :=
  PackedRows.bankOf (PackedRows.selected (BootBlockRows.rows c x m)) m

def checkBlocks : Bool :=
  let b := blocks c x m
  BootBlockRows.checkFits c x m && PackedRows.checkPadding p.mask b.1 &&
    PackedRows.checkCells b p.mask p.rows

def messages (m : Nat) :
    LogUpCircuit.Input BootBlockCells.channel.toRaw.arity (BootBlockRows.capacity c cap m + m) SP1Field :=
  PackedRows.readRanked (BootBlockRows.rows c x m) (blocks c x m) id BootBlockCells.channel _
    (BootBlockRows.rows_length c x m)

theorem blocks_iff (valid : Advice.Valid x) (limit : m ≤ 2^27) :
    checkBlocks c x p = true ∧ LogUpCircuit.Balanced (messages c x m) ↔
      BootBlockCells.Installed c x m p.mask.toList p.rows := by
  simp only [checkBlocks, messages, Bool.and_eq_true, BootBlockRows.checkFits_iff,
    PackedRows.checkPadding_iff, PackedRows.checkCells_iff, PackedRows.readRanked_iff,
    BootBlockCells.Installed, PackedRows.Installed, and_assoc]
  rw [PackedRows.wiredWith_iff _ _ _ _
    (PackedRows.valid_iff BootBlockCells.channel _ (BootBlockRows.binary c x m valid)
      (BootBlockCells.ledger_fits c x limit) p.mask)]
  simp only [PackedRows.Valid, PackedRows.project, List.map_id, blocks]
  tauto

end SP1Clean.Export.BootTables.Streams
