module

public import SP1Clean.Export.BootBlockRows
public import SP1Clean.Native.Operations.WriteBlockSource
public import ToClean.Air.PackedProvider
import SP1Clean.Export.BootBlockKeys

/-! # Fixed WRITE block positions from three variable prefixes

The verifier allocates at most one candidate of each kind per physical
slot. The auxiliary ledger charges all four sites, even for vacant rows.
An omitted live block would overflow the native table on its own.
-/

public section

open Clean

namespace SP1Clean.Export.BootBlockCells

open Air.Flat Circuit Gadgets Semantics FormalModel BootExecution WriteEffects BootStreamRows

variable {cap : AdviceCapacity} {width m : Nat}

/-- The ordinal separates identical bytes at different physical positions. -/
@[expose] def channel : Channel SP1Field (ProvablePair field StreamBlock) where
  name := "sp1.boot.stream_blocks"
  Guarantees _ _ := True

theorem ledger_fits (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (limit : m ≤ 2^27) : (BootBlockRows.rows c x m).length + m < ringChar SP1Field := by
  rw [ZMod.ringChar_zmod_n]
  have small : 4 * 2^27 < SP1Prime := by decide
  have len := BootBlockRows.length_le c x m
  omega

/-- Omitted-tag tests and all fixed fields of the dense destination array. -/
@[expose] def Installed (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (m : Nat) (flags : List SP1Field) (rows : List (Array SP1Field)) : Prop :=
  BootBlockRows.Fits c x m ∧
  PackedRows.Installed channel (BootBlockRows.rows c x m) m flags rows

/-- Saturating a single segment is allowed. The first omitted candidate
of each segment suffices to detect overflow before concatenation. -/
theorem installed_iff (c : BootClaim) (x : Advice cap c.publicInputs.replies.length SP1Field)
    (input : TableSlots.Input width m SP1Field) (mask : (PrefixMask.circuit m).Spec input.1)
    (valid : Advice.Valid x) (small : publicCost c cap < 2^48) (limit : m ≤ 2^27)
    (source target : HostState)
    (same : WriteStreams.fromEndpoints source target = streams c (Advice.endpoint c x)) :
    Installed c x m input.1.toList (input.2.toList.map Vector.toArray) ↔
      WitnessGeneration.Fits (blockComponent (p := SP1Prime) source target)
        ((TableSlots.opened input).map Vector.toArray) := by
  let s := streams c (Advice.endpoint c x)
  let xs := dataBlocks (p := SP1Prime) s
  let t := StaticTable.ofRows "sp1.native.write_stream_blocks" xs
  have inventoryOk := inventory c x valid small
  have eq : blockTable (p := SP1Prime) (.fromEndpoints source target) = t := by
    rw [same, blockTable, ite_eq_left inventoryOk]
  have rows (fit : BootBlockRows.Fits c x m) :=
    PackedRows.installed_iff channel (BootBlockRows.rows c x m) "sp1.native.write_stream_blocks"
      xs (BootBlockRows.nodup_blocks _ inventoryOk) (BootBlockRows.binary c x m valid)
      (ledger_fits c x limit) (BootBlockRows.selected_eq c x m valid fit) input mask
  erw [blockComponent, StaticTable.payload_fits_iff]
  rw [eq]
  constructor
  · rintro ⟨fit, ok⟩
    exact (rows fit).mp ok
  · rintro ⟨counts, ok⟩
    have fits : t.height ≤ m := by
      have len := congrArg List.length ok
      simp only [TableSlots.opened, List.length_map, StaticTable.payloadCells, List.length_mapIdx,
        Vector.length_toList, List.length_take] at len
      exact len ▸ Nat.min_le_right _ _
    have space : xs.length ≤ m := (StaticTable.length_le_height t).trans fits
    have fit := BootBlockRows.fits_of_length_le c x m valid space
    exact ⟨fit, (rows fit).mpr ⟨counts, ok⟩⟩

end SP1Clean.Export.BootBlockCells
