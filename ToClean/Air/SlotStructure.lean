module

public import ToClean.Air.SlotAssignment

/-! # Fixed-column checks at public slot offsets

A preallocated table has a verifier-owned height and fixed cells at each occupied
index. Its original fixed expressions are rebound onto the padded physical slots.
The multiplicity and witness columns remain private.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.SlotEnsemble
open Circuit WitnessGeneration

variable {F : Type} [FiniteField F]

/-- Fixed equations and occupancy at a single original preallocated index. -/
def fixedAt {I : TypeMap} [ProvableType I] (mode : PreallocatedMode F I) (b : Block F)
    (i : Fin b.capacity) : List (Expression F) :=
  let present := i.val < mode.height.toNat
  (b.input.1[i] - .const (if present then 1 else 0)) ::
    (if present then (FixedCellConstraints.expressions mode (UInt64.ofNat i.val)).map
      (RowConstraints.onRow b.input.2[i]) else [])

-- Per-index equations use the native fixed expression program exactly at its original index.
private theorem fixedAt_iff {I : TypeMap} [ProvableType I] (mode : PreallocatedMode F I)
    (b : Block F) (i : Fin b.capacity) (env : Environment F) :
    (∀ e ∈ fixedAt mode b i, e.eval env = 0) ↔
      (eval env b.input.1)[i.val] = (if i.val < mode.height.toNat then 1 else 0) ∧
      (i.val < mode.height.toNat → (FixedCellConstraints.circuit mode (UInt64.ofNat i.val) b.component.width).Spec
        (eval env b.input.2)[i.val]) := by
  simp only [fixedAt, List.forall_mem_cons]
  simp only [circuit_norm, sub_eq_zero, ProvableType.Clean.getElem_eval_fields]
  apply and_congr_right
  intro _
  by_cases h : i.val < mode.height.toNat
  · simp only [h, ↓reduceIte, true_implies, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, RowConstraints.eval_onRow, getElem_eval_vector]
    rfl
  · simp [h]

/-- Fixed column equations in their final positions in the verifier's assignment.
If the fixed provider cannot fit, the constant equation makes setup unsatisfiable. -/
def Block.fixed (b : Block F) : List (Expression F) :=
  match b.component.generation with
  | .demand _ => []
  | .preallocated mode =>
    if mode.height.toNat ≤ b.capacity then (List.finRange b.capacity).flatMap fun i => fixedAt mode b i
    else [1]

private theorem rowWidths (b : Block F) (env : Environment F) :
    ∀ r ∈ b.rows env, r.size = b.component.width := by
  intro r mem
  obtain ⟨i, _, rfl⟩ := (b.mem_rows env r).mp mem
  exact Vector.size_toArray ..

/-- For every valid private prefix, the public-layout equations check the original
fixed cells and height. The row-index type bounds any legal allocation. -/
theorem Block.fixed_iff (b : Block F) (env : Environment F) (cap : b.capacity ≤ UInt64.size)
    (mask : (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input).1) :
    (∀ e ∈ b.fixed, e.eval env = 0) ↔ WitnessGeneration.Fits b.component (b.rows env) := by
  obtain ⟨k, room, flags⟩ := mask
  have rows := b.rows_eq_opened env ⟨k, room, flags⟩
  rw [TableSlots.opened, TableSlots.height_eq _ room flags] at rows
  have cells : b.rows env = ((eval env b.input.2).toList.take k).map Vector.toArray := by
    simpa only [circuit_norm] using rows
  have count : (b.rows env).length = k := by simp [cells, room]
  have get (i : Nat) (hi : i < k) : (b.rows env)[i]'(by omega) = ((eval env b.input.2)[i]).toArray := by
    simp [cells]
  have activity (i : Fin b.capacity) : (eval env b.input.1)[i.val] = if i.val < k then 1 else 0 := by
    simpa only [circuit_norm] using flags i
  simp only [WitnessGeneration.Fits, count, and_iff_right (room.trans cap), and_iff_right (rowWidths b env)]
  cases gen : b.component.generation with
  | demand _ => simp [Block.fixed, gen, FixedCellConstraints.TableHolds]
  | preallocated mode =>
    simp only [Block.fixed, gen, FixedCellConstraints.TableHolds, count]
    split
    next enough =>
      rw [show (∀ e ∈ (List.finRange b.capacity).flatMap (fixedAt mode b), e.eval env = 0) ↔
        ∀ i : Fin b.capacity, ∀ e ∈ fixedAt mode b i, e.eval env = 0 from by
          constructor
          · intro checked i e he; exact checked e (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, he⟩)
          · intro checked e he; obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he; exact checked i e hi]
      simp only [fixedAt_iff]
      constructor
      · intro valid
        have mask' (i : Fin b.capacity) :
            (eval env b.input).1[i] = if i.val < mode.height.toNat then 1 else 0 := by
          simpa only [circuit_norm] using (valid i).1
        have same := (TableSlots.height_eq _ room flags).symm.trans (TableSlots.height_eq _ enough mask')
        refine ⟨same, ?_⟩
        intro i hi
        have h := (valid ⟨i, hi.trans_le room⟩).2 (same ▸ hi)
        simpa only [FixedCellConstraints.circuit, RowConstraints.assertions, get i hi] using h
      · rintro ⟨same, valid⟩ i
        refine ⟨same ▸ activity i, ?_⟩
        intro hi
        have hk : i.val < k := same ▸ hi
        simpa only [FixedCellConstraints.circuit, RowConstraints.assertions, get i.val hk] using valid i.val hk
    next small => simp [show k ≠ mode.height.toNat by omega, circuit_norm]

private theorem layout_capacities (off : Nat) (xs : List (Component F × Nat)) :
    (layout off xs).map Block.capacity = xs.map Prod.snd := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih => simp [layout, ih]

theorem blocks_capacities {P : TypeMap} [ProvableType P] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length) :
    (blocks ens caps).map Block.capacity = caps.toList := by
  simp [blocks, layout_capacities, List.map_snd_zip]

private theorem rows_le (b : Block F) (env : Environment F) : (b.rows env).length ≤ b.capacity := by
  simp only [Block.rows, List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [Block.slots])

private theorem count_le (name : String) (cs : List (Component F)) {hs caps : List Nat} (smaller : List.Forall₂ (· ≤ ·) hs caps) :
    (List.zipWith (fun c h => h * c.operations.interactions.countP (·.channel.name == name)) cs hs).sum ≤
    (List.zipWith (fun c h => h * c.operations.interactions.countP (·.channel.name == name)) cs caps).sum := by
  induction smaller generalizing cs with
  | nil => rfl
  | cons head _ ih =>
    cases cs with
    | nil => rfl
    | cons c cs => exact Nat.add_le_add (Nat.mul_le_mul_right _ head) (ih cs)

/-- A budget that fits in the field pays for every possible occupancy without a
witness-dependent bound in the circuit. The exact native check remains available
for a budget whose worst case exceeds the field. -/
theorem interactionsFit_of_caps [ComputableRingChar F] {P : TypeMap} [ProvableType P] (ens : Ensemble F P)
    (caps : Vector Nat ens.tables.length) (env : Environment F) (fit : ens.interactionsFit .logUp caps.toList = true) :
    ens.interactionsFit .logUp ((rows ens caps env).map List.length) = true := by
  have smaller : List.Forall₂ (· ≤ ·) ((rows ens caps env).map List.length) caps.toList := by
    rw [← blocks_capacities ens caps]
    simp only [rows, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun b _ => rows_le b env
  simp only [Ensemble.interactionsFit, List.all_eq_true, Balance.logUp, decide_eq_true_eq] at fit ⊢
  intro ch registered
  exact lt_of_le_of_lt (Nat.add_le_add_left (count_le ch.name ens.tables smaller) _) (fit ch registered)

/-- The fixed column and height equations replace structural assembly checks on the same assignment. -/
theorem fixedTables_iff {P : TypeMap} [ProvableType P] (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)
    (env : Environment F) (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size)
    (mask : ∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input).1) :
    (∀ b ∈ blocks ens caps, ∀ e ∈ b.fixed, e.eval env = 0) ↔
      List.Forall₂ WitnessGeneration.Fits ens.tables (rows ens caps env) := by
  have reg := blocks_components ens caps
  unfold rows
  conv_rhs => rw [← reg]
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  apply forall₂_congr
  intro b mem
  have bound := bounded b.capacity (blocks_capacities ens caps ▸ List.mem_map_of_mem mem)
  exact b.fixed_iff env bound (mask _ mem)

/-- Arithmetic row, fixed-column and channel assertions alone check a padded
assignment when the public budget pays for all potential channel occurrences. -/
theorem arithmetic_iff [ComputableRingChar F] {P : TypeMap} [ProvableType P] (ens : Ensemble F P)
    (caps : Vector Nat ens.tables.length) (cells : Vector F (width ens caps))
    (bounded : ∀ n ∈ caps.toList, n ≤ UInt64.size) (fit : ens.interactionsFit .logUp caps.toList = true) :
    let env := Environment.fromArray cells.toArray (.empty F)
    Accepts ens caps cells ↔ (∀ b ∈ blocks ens caps, b.Checked env) ∧
      (∀ b ∈ blocks ens caps, ∀ e ∈ b.fixed, e.eval env = 0) ∧
      ∀ ch ∈ ens.channels, ∃ c, channel? ens caps ch = some c ∧ c.Spec cells := by
  intro env
  unfold Accepts
  dsimp only
  rw [and_iff_right (interactionsFit_of_caps ens caps env fit)]
  have fixedChecks (checked : ∀ b ∈ blocks ens caps, b.Checked env) :=
    fixedTables_iff ens caps env bounded (fun b hb => by
      simpa only [circuit_norm] using ((b.checked_iff env).mp (checked b hb)).1)
  constructor
  · rintro ⟨fixed, checked, channels⟩
    exact ⟨checked, (fixedChecks checked).mpr fixed, channels⟩
  · rintro ⟨checked, fixed, channels⟩
    exact ⟨(fixedChecks checked).mp fixed, checked, channels⟩

end Clean.Air.Flat.SlotEnsemble
