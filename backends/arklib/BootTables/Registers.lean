module

public import BootTables.Provider
public import BootTables.RegisterGates
public import SP1Clean.Export.BootChangeCheck
import SP1Clean.Export.BootHintSource
public import SP1Clean.Export.PrivateRegisterProvider
import ToClean.Air.StaticMembershipCells

/-! # Register provider columns at public offsets

The 32 words come from the same edits as the final-memory channel. The
register numbers and eligibility tags are fixed by position. All seven cells
per row, including each arbitrary signed count, must be the physical cells
on which the ensemble checks its channel ledger.
-/

public section

open Clean

namespace SP1Clean.Export.BootTables.Registers
open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload FinalMemoryChange
open CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

private abbrev provider (t : MemorySnapshot) :=
  (FinalRegisterValue.membership (p := SP1Prime) t).component (FinalRegisterValue.membership_height_lt_uint64 t)

private theorem size_eq (t : MemorySnapshot) :
    (FinalRegisterValue.membership (p := SP1Prime) t).height = 32 := by
  change 2 ^ Nat.clog 2 (t.registerTable (p := SP1Prime)).length = 32
  rw [t.registerTable_length]
  rfl

private theorem rows_iff (t : MemorySnapshot) (rs : List (Array SP1Field)) :
    WitnessGeneration.Fits (provider t) rs ↔
      ∃ counts : Vector SP1Field 32, rs = (FinalRegisterValue.membership t).payloadCells counts.toList := by
  rw [provider, StaticTable.membership_fits_iff, size_eq]

variable {n : Nat}

private theorem registers_iff (s t : MemorySnapshot) (words : Opening n SP1Field)
    (good : BootChangeCheck.Accepts s words)
    (decoded : t = s.applyPatch (BootChangeCheck.entries words)) (rs : List (Array SP1Field)) :
    (∃ x, (PrivateRegisterProvider.circuit s n).Spec (words, x) ∧
      rs = PrivateRegisterProvider.cells x) ↔ WitnessGeneration.Fits (provider t) rs := by
  rw [rows_iff, decoded]
  constructor
  · rintro ⟨x, ok, rfl⟩
    refine ⟨x.map Prod.snd, ?_⟩
    rw [BootChangeCheck.entries]
    exact PrivateRegisterProvider.cells_of_spec (x := (words, x)) s ok
  · rintro ⟨counts, rfl⟩
    obtain ⟨_, slots, rfl, _⟩ := (BootChangeCheck.accepts_iff ..).mp good
    rw [BootChangeCheck.entries_encode]
    let target := s.applyPatch (slots.toList.filterMap id)
    refine ⟨PrivateRegisterProvider.rows target counts, ?_, (PrivateRegisterProvider.cells_rows target counts).symm⟩
    apply (PrivateRegisterProvider.circuit_spec s _).mpr
    intro i
    simp only [PrivateRegisterProvider.rows, PrivateRegisterProvider.withCounts,
      PrivateRegisterProvider.values, Vector.getElem_zip, Vector.getElem_ofFn]
    have bound : (PrivateRegisterProvider.location i).busAddress < 2^48 := by
      have h := (BitVec.ofNat 5 i.val).isLt
      change (BitVec.ofNat 5 i.val).toNat < 2^48
      omega
    exact ⟨read_slots s slots _ bound, Word.isU64_ofBitVec64 _⟩

open SlotEnsemble

/-- The final register bank follows its physical registry position. -/
@[expose] def position := WriteMixedFixedResources.position (.final false)

/-- The target register provider always occupies the first 32 slots. -/
def pattern (cap : Nat) : List SP1Field :=
  List.ofFn fun i : Fin cap => if i.val < 32 then 1 else 0

/-- The 32 physical rows must equal the public indices, the four certified
limbs, tag one and the same private multiplicity. The remaining slots are
vacant. An allocation smaller than 32 never accepts. -/
@[expose] def Installed (c : BootClaim) (caps : Vector Nat 130) (words : Opening n SP1Field) (cells : Array SP1Field) : Prop :=
  publicProvider c caps position cells fun m flags rows =>
    32 ≤ m ∧ flags = pattern m ∧
    ∃ rs : PrivateRegisterProvider.Rows SP1Field,
      (∃ aux, Gates.Holds (PrivateRegisterProvider.circuit c.image.memorySnapshot n) (words, rs) aux) ∧
      rows.take 32 = PrivateRegisterProvider.cells rs

private theorem mask_and_rows {width m : Nat} (input : TableSlots.Input width m SP1Field)
    (mask : (Gadgets.PrefixMask.circuit m).Spec input.1)
    (rs : List (Array SP1Field)) (len : rs.length = 32) :
    (32 ≤ m ∧ input.1.toList = pattern m ∧
      (input.2.toList.map Vector.toArray).take 32 = rs) ↔
      (TableSlots.opened input).map Vector.toArray = rs := by
  obtain ⟨k, room, flags⟩ := mask
  rw [TableSlots.opened, TableSlots.height_eq _ room flags, List.map_take]
  constructor
  · rintro ⟨fit, bits, values⟩
    have eq : k = 32 := by
      have prefixMask (i : Fin m) :
          input.1[i] = if i.val < 32 then 1 else 0 := by
        have atIndex := congrArg (fun xs : List SP1Field => xs[i.val]?) bits
        simpa [pattern, i.isLt] using atIndex
      exact (TableSlots.height_eq _ room flags).symm.trans (TableSlots.height_eq _ fit prefixMask)
    exact eq ▸ values
  · intro values
    have eq : k = 32 := by simpa [room, len] using congrArg List.length values
    subst k
    refine ⟨room, ?_, values⟩
    apply List.ext_getElem
    · simp [pattern]
    · intro i hi _
      simp only [Vector.length_toList] at hi
      simpa only [Vector.getElem_toList, pattern, List.getElem_ofFn, Fin.getElem_fin] using flags ⟨i, hi⟩

/-- Substitute the public register wiring at its exact block. The remaining
constraints and the complete physical ledger still see the original cells. -/
theorem «matches» (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events)
    (words : Opening n SP1Field) (cells : SlotInput ctx caps SP1Field)
    (good : BootChangeCheck.Accepts c.image.memorySnapshot words)
    (decoded : ctx.target.sail.memorySnapshot =
      c.image.memorySnapshot.applyPatch (BootChangeCheck.entries words)) :
    Slots.MatchesFixed (assembly ctx) (capacities ctx caps) cells.toArray position
      (Installed c caps words cells.toArray) := by
  let slot := targetMemorySlot ctx false
  have found : (assembly ctx).tables[position]? = some (provider ctx.target.sail.memorySnapshot) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  unfold Installed
  refine provider_matches c caps ctx events cells position (by decide) _ found _ ?_
  intro width m input mask _
  have same (rs : PrivateRegisterProvider.Rows SP1Field) :=
    Gates.exists_iff _ (RegisterGates.circuit_local c.image.memorySnapshot n) (words, rs)
      (PrivateRegisterProvider.assumptions _ _)
  simp only [same]
  rw [← registers_iff _ _ _ good decoded]
  constructor
  · rintro ⟨room, flags, rs, check, vals⟩
    exact ⟨rs, check, (mask_and_rows input mask _ (List.length_ofFn ..)).mp ⟨room, flags, vals⟩⟩
  · rintro ⟨rs, check, vals⟩
    obtain ⟨room, flags, eq⟩ := (mask_and_rows input mask _ (List.length_ofFn ..)).mpr vals
    exact ⟨room, flags, rs, check, eq⟩

end SP1Clean.Export.BootTables.Registers
