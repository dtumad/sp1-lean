import CleanArkLib.Slots
import SP1Clean.Export.BootChangeCheck
import SP1Clean.Export.BootHintSource
import SP1Clean.Export.BootGeometry
import SP1Clean.Export.PrivateRegisterProvider
import ToClean.Air.StaticMembershipTable

/-! # Register provider columns at public offsets

The 32 words come from the same edits as the final-memory channel. The
register numbers and eligibility tags are fixed by position. All seven cells
per row, including each arbitrary signed count, must be the physical cells
on which the ensemble checks its channel ledger.
-/

namespace SP1Clean.Export.BootTables.Registers
open Air.Flat Circuit Semantics Machine FormalModel Soundness BootExecution
open NativeShard.SpatialReads.Payload FinalMemoryChange
open CleanArkLib.TableSystem
attribute [local irreducible] assembly
attribute [local instance 2000] FiniteField.instDecidableEq

private abbrev F := ZMod SP1Prime
private abbrev provider (t : MemorySnapshot) :=
  (FinalRegisterValue.membership (p := SP1Prime) t).component (FinalRegisterValue.membership_height_lt_uint64 t)

private theorem size_eq (t : MemorySnapshot) :
    (FinalRegisterValue.membership (p := SP1Prime) t).height = 32 := by
  change 2 ^ Nat.clog 2 (t.registerTable (p := SP1Prime)).length = 32
  rw [t.registerTable_length]
  rfl

-- The membership constructor copies the count column without allocating
-- witness variables. No nonzero-count hypothesis is allowed here.
private theorem built (t : StaticTable F RegisterSnapshotRow) (bound : t.height < UInt64.size)
    (counts : Vector F t.height) :
    WitnessGeneration.Fits (t.component bound) (t.payloadCells counts.toList) := by
  let f (i : Fin t.height) := counts[i.val]
  let table := t.buildMembership bound f (.empty F)
  let c := t.component bound
  have same : table.table = t.payloadCells counts.toList := by
    let row (x : ProvablePair (StaticTable.Entry RegisterSnapshotRow) field F) :=
      (toElements x).toArray
    refine Eq.trans (b := (t.payloadInputs f).map row) ?_ ?_
    · change (t.payloadInputs f).map (fun x : ProvablePair (StaticTable.Entry RegisterSnapshotRow) field F =>
        c.buildRow x table.data (.empty F)) = _
      exact List.map_congr_left fun x _ => c.buildRow_of_localLength_zero x table.data (.empty F) rfl
    · apply List.ext_getElem
      · simp [StaticTable.payloadCells, StaticTable.payloadInputs_length]
      · intro i hi _
        simp only [List.getElem_map, StaticTable.payloadInputs, List.getElem_ofFn,
          StaticTable.payloadCells, List.getElem_mapIdx, Vector.getElem_toList, f, row]
  rw [← same]
  exact ⟨table.length_le, table.uniform_width, (FixedCellConstraints.tableHolds_iff ..).mpr table.fixed_rows_match⟩

private theorem rows_iff (t : MemorySnapshot) (rs : List (Array F)) :
    WitnessGeneration.Fits (provider t) rs ↔
      ∃ counts : Vector F 32, rs = (FinalRegisterValue.membership t).payloadCells counts.toList := by
  let tab := FinalRegisterValue.membership (p := SP1Prime) t
  constructor
  · intro fit
    let physical : Table F := {
      component := provider t
      table := rs
      data := { tables := fun _ n => (rs.map (rowPrefix n)).toArray, publicInput := #[] }
      length_le := fit.1
      uniform_width := fit.2.1
      fixed_rows_match := (FixedCellConstraints.tableHolds_iff ..).mp fit.2.2
      data_consistent := rfl }
    have height : rs.length = tab.height := physical.fixed_rows_match.1
    let counts : Vector F 32 := ⟨(StaticTable.payloadCounts RegisterSnapshotRow rs).toArray,
      by simp only [StaticTable.payloadCounts, List.size_toArray, List.length_map, height, tab, size_eq]⟩
    refine ⟨counts, ?_⟩
    simpa only [counts, Vector.toList_mk, List.toList_toArray] using
      (tab.membershipCells_counts (FinalRegisterValue.membership_height_lt_uint64 t) physical rfl).symm
  · rintro ⟨counts, rfl⟩
    simpa only [Vector.toList_cast] using
      built tab (FinalRegisterValue.membership_height_lt_uint64 t) (counts.cast (size_eq t).symm)

variable {n : Nat}

private theorem registers_iff (s t : MemorySnapshot) (words : Opening n F)
    (good : BootChangeCheck.Accepts s words)
    (decoded : t = s.applyPatch (BootChangeCheck.entries words)) (rs : List (Array F)) :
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
    exact ⟨read_slots s slots _ bound, Target.isU64_bitVecToWord _⟩

open SlotEnsemble

/-- The final register bank follows its physical registry position. -/
def position := WriteMixedFixedResources.position (.final false)

private def block? (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :=
  (blocks (assembly ctx) (capacities ctx caps))[position]?

private theorem registered (ctx : InstalledAssembly.Context) (caps : Vector Nat 130) :
    ∃ b, block? ctx caps = some b ∧ b.component = provider ctx.target.sail.memorySnapshot := by
  let slot := targetMemorySlot ctx false
  have found : (assembly ctx).tables[position]? = some (provider ctx.target.sail.memorySnapshot) :=
    (List.getElem?_eq_getElem slot.index.isLt).trans (congrArg some slot.component_eq)
  rw [← blocks_components _ (capacities ctx caps), List.getElem?_map] at found
  exact Option.map_eq_some_iff.mp found

-- Only the offset, capacity and width determine the fields to read.
private theorem same_input (a b : Block F) (env : Environment F)
    (geometry : (a.offset, a.capacity, a.component.width) = (b.offset, b.capacity, b.component.width)) :
    (eval env a.input).1.toList = (eval env b.input).1.toList ∧
    (eval env a.input).2.toList.map Vector.toArray = (eval env b.input).2.toList.map Vector.toArray := by
  simp only [Block.input, Prod.mk.injEq] at geometry ⊢
  rw [geometry.1, geometry.2.1, geometry.2.2]
  exact ⟨rfl, rfl⟩

private def pattern (cap : Nat) : List F :=
  List.ofFn fun i : Fin cap => if i.val < 32 then 1 else 0

/-- The 32 physical rows must equal the public indices, the four certified
limbs, tag one and the same private multiplicity. The remaining slots are
vacant. An allocation smaller than 32 never accepts. -/
def Installed (c : BootClaim) (caps : Vector Nat 130) (words : Opening n F) (cells : Array F) : Prop :=
  ∃ b, block? (context c [] (c.boot [])) caps = some b ∧
    let x := eval (Environment.fromArray cells (.empty F)) b.input
    32 ≤ b.capacity ∧ x.1.toList = pattern b.capacity ∧
    ∃ rs, (PrivateRegisterProvider.circuit c.image.memorySnapshot n).Spec (words, rs) ∧
      (x.2.toList.map Vector.toArray).take 32 = PrivateRegisterProvider.cells rs

private theorem mask_and_rows (b : Block F) (env : Environment F)
    (mask : (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input).1)
    (rs : List (Array F)) (len : rs.length = 32) :
    (32 ≤ b.capacity ∧ (eval env b.input).1.toList = pattern b.capacity ∧
      ((eval env b.input).2.toList.map Vector.toArray).take 32 = rs) ↔ b.rows env = rs := by
  rw [b.rows_eq_opened env mask]
  obtain ⟨k, room, flags⟩ := mask
  rw [TableSlots.opened, TableSlots.height_eq _ room flags, List.map_take]
  constructor
  · rintro ⟨fit, bits, values⟩
    have eq : k = 32 := by
      have prefixMask (i : Fin b.capacity) :
          (eval env b.input).1[i] = if i.val < 32 then 1 else 0 := by
        have atIndex := congrArg (fun xs : List F => xs[i.val]?) bits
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
theorem installed_iff (c : BootClaim) (caps : Vector Nat 130) (ctx : InstalledAssembly.Context)
    (events : c.limits.events = ctx.limits.events) (pub : SP1PublicIO F)
    (words : Opening n F) (cells : SlotInput ctx caps F)
    (good : BootChangeCheck.Accepts c.image.memorySnapshot words)
    (decoded : ctx.target.sail.memorySnapshot =
      c.image.memorySnapshot.applyPatch (BootChangeCheck.entries words)) :
    let ens := assembly ctx
    let hs := capacities ctx caps
    Slots.LocalWith ens hs pub cells
      (Slots.ReplaceFixed ens hs position cells.toArray (Installed c caps words cells.toArray)) ↔
    Slots.Local ens hs pub cells := by
  obtain ⟨a, publicBlock, _⟩ := registered (context c [] (c.boot [])) caps
  obtain ⟨b, found, reg⟩ := registered ctx caps
  have geom := congrArg (fun xs => xs[position]?)
    (slot_geometry_eq (context c [] (c.boot [])) ctx caps events)
  unfold block? at publicBlock found
  simp only [List.getElem?_map, publicBlock, found, Option.map_some, Option.some.injEq] at geom
  apply Slots.replace_fixed_iff _ _ _ _ found
  intro _ mask
  let env := Environment.fromArray cells.toArray (.empty F)
  have cap : a.capacity = b.capacity := congrArg (fun t => t.2.1) geom
  obtain ⟨bits, rows⟩ := same_input a b env geom
  dsimp only [env] at bits rows
  simp only [Installed, block?, publicBlock, Option.some.injEq, exists_eq_left', bits, rows, cap,
    reg, ← registers_iff _ _ _ good decoded]
  constructor
  · rintro ⟨room, flags, rs, check, vals⟩
    exact ⟨rs, check, (mask_and_rows b env mask _ (List.length_ofFn ..)).mp ⟨room, flags, vals⟩⟩
  · rintro ⟨rs, check, vals⟩
    obtain ⟨room, flags, eq⟩ := (mask_and_rows b env mask _ (List.length_ofFn ..)).mpr vals
    exact ⟨room, flags, rs, check, eq⟩

end SP1Clean.Export.BootTables.Registers
