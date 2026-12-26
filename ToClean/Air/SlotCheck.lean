module

public import ToClean.Air.SlotStructure

/-! # Executable checks at public slot capacities

A field-only opening can be checked by reassembling just its occupied rows and
using the indexed native checker. Verify the masks before discarding vacant
slots, so a gap in a prefix cannot be hidden by compacting its rows.
-/

@[expose] public section

namespace Clean.Air.Flat.SlotEnsemble
open Circuit

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- Compare every flag to the prefix of the counted length. -/
def checkMask {n : Nat} (flags : Vector F n) : Bool :=
  let k := Gadgets.PrefixMask.length flags
  (List.finRange n).all fun i => flags[i] == if i.val < k then 1 else 0

theorem checkMask_iff {n : Nat} (flags : Vector F n) :
    checkMask flags = true ↔ (Gadgets.PrefixMask.circuit n).Spec flags := by
  simp only [checkMask, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro mask
    exact ⟨_, by simpa [Gadgets.PrefixMask.length] using
      List.countP_le_length (p := fun x : F => x == 1) (l := flags.toList), mask⟩
  · rintro ⟨k, room, flagsAt⟩
    rw [Gadgets.PrefixMask.count_eq flags room flagsAt]
    exact flagsAt

/-- Inspect just the flag range to count or validate occupied rows. -/
def Block.flags (b : Block F) (env : Environment F) : Vector F b.capacity :=
  valueFromOffset (fields b.capacity) b.offset env

theorem Block.flags_eq (b : Block F) (env : Environment F) :
    b.flags env = eval env b.input.1 := by
  rw [flags, ← eval_varFromOffset_valueFromOffset]
  simp only [Block.input, ProvableType.Clean.varFromOffset_pair]

/-- Read one row at its installed offset without building the entire variable vector. -/
def Block.rowAt (b : Block F) (env : Environment F) (i : Fin b.capacity) : Vector F b.component.width :=
  valueFromOffset (fields b.component.width) (b.offset + b.capacity + b.component.width * i.val) env

theorem Block.rowAt_eq (b : Block F) (env : Environment F) (i : Fin b.capacity) :
    b.rowAt env i = eval env b.input.2[i] := by
  rw [rowAt, ← eval_varFromOffset_valueFromOffset]
  simp only [Block.input, ProvableType.Clean.varFromOffset_pair, ProvableType.Clean.varFromOffset_vector,
    Vector.getElem_mapRange, circuit_norm]

/-- Read a whole block at once, without allocating or evaluating a vector
of variable expressions for each slot. -/
def Block.values (b : Block F) (env : Environment F) : TableSlots.Input b.component.width b.capacity F :=
  valueFromOffset (TableSlots.Input b.component.width b.capacity) b.offset env

theorem Block.values_eq (b : Block F) (env : Environment F) :
    b.values env = eval env b.input :=
  (eval_varFromOffset_valueFromOffset ..).symm

/-- Read every physical pair, including the inactive suffix. -/
def Block.slotValues (b : Block F) (env : Environment F) : List (TableSlots.Slot b.component.width F) :=
  let data := b.values env
  (List.finRange b.capacity).map fun i => (data.1[i], data.2[i])

theorem Block.slotValues_eq (b : Block F) (env : Environment F) :
    b.slotValues env = b.slots.map fun slot => (env slot.1, eval env slot.2) := by
  simp only [slotValues, values_eq, slots, List.map_map, Function.comp_def, circuit_norm,
    ProvableType.Clean.getElem_eval_fields, getElem_eval_vector]

/-- Evaluate the original fixed-input equations at each occupied public index.
The flag checks also reject any wrong preallocated height, including overflow. -/
def Block.checkFixed (b : Block F) (env : Environment F) : Bool :=
  match b.component.generation with
  | .demand _ => true
  | .preallocated mode =>
    if mode.height.toNat ≤ b.capacity then
      let flags := b.flags env
      (List.finRange b.capacity).all fun i =>
        let present := i.val < mode.height.toNat
        flags[i] == (if present then 1 else 0) &&
          if present then
            let row := Environment.fromArray (b.rowAt env i).toArray (.empty F)
            (FixedCellConstraints.expressions mode (UInt64.ofNat i.val)).all fun e => row e == 0
          else true
    else false

theorem Block.checkFixed_iff (b : Block F) (env : Environment F) :
    b.checkFixed env = true ↔ ∀ e ∈ b.fixed, e.eval env = 0 := by
  cases gen : b.component.generation with
  | demand _ => simp [checkFixed, fixed, gen]
  | preallocated mode =>
    by_cases room : mode.height.toNat ≤ b.capacity
    · simp only [checkFixed, fixed, gen, room, ↓reduceIte, List.all_eq_true, List.forall_mem_flatMap,
        fixedAt_iff, Bool.and_eq_true, beq_iff_eq, flags_eq, rowAt_eq, Fin.getElem_fin, getElem_eval_vector]
      refine forall₂_congr fun i _ => and_congr_right fun _ => ?_
      by_cases present : i.val < mode.height.toNat
      · simp only [present, ↓reduceIte, true_implies, List.all_eq_true, beq_iff_eq]
        rfl
      · simp [present]
    · simp [checkFixed, fixed, gen, room, circuit_norm]

/-- Check occupancy and row equations without imposing any channel balance.
The supplied row equations may include coefficients read from the opening. -/
def Block.checkRows (b : Block F) (env : Environment F) (es : List (Expression F)) : Bool :=
  let flags := b.flags env
  checkMask flags && (List.finRange b.capacity).all fun i =>
    flags[i] != 1 ||
      let row := Environment.fromArray (b.rowAt env i).toArray (.empty F)
      es.all fun e => e.eval row == 0

theorem Block.checkRows_iff (b : Block F) (env : Environment F) (es : List (Expression F)) :
    b.checkRows env es = true ↔ (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1) ∧
      ∀ r ∈ b.rows env, ∀ e ∈ es, e.eval (.fromArray r (.empty F)) = 0 := by
  simp only [checkRows, flags_eq, rowAt_eq, Bool.and_eq_true, checkMask_iff,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne, or_iff_not_imp_left, not_not,
    Fin.getElem_fin, ProvableType.Clean.getElem_eval_fields, beq_iff_eq, rows, slots,
    List.forall_mem_map, List.mem_filter, and_imp]

theorem Block.checkRows_iff_checked (b : Block F) (env : Environment F) :
    b.checkRows env b.component.operations.constraints = true ↔ b.Checked env :=
  (b.checkRows_iff env _).trans (b.checked_iff env).symm

variable (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)

/-- Reconstruct only occupied rows, preserving their order for witness checks. -/
def Block.occupied (b : Block F) (env : Environment F) : List (Array F) :=
  let flags := b.flags env
  ((List.finRange b.capacity).filter fun i => flags[i] == 1).map fun i => (b.rowAt env i).toArray

theorem Block.occupied_eq (b : Block F) (env : Environment F) :
    b.occupied env = b.rows env := by
  simp only [occupied, flags_eq, rowAt_eq, rows, slots, List.filter_map, List.map_map,
    Function.comp_def, Fin.getElem_fin, ProvableType.Clean.getElem_eval_fields]

/-- Recover the submitted header and physical arrays exactly once, then check the
reconstructed witness. Failure of the fixed-column or shape checks is fatal. -/
def checkWith (cells : Vector F (width ens caps)) (accept : EnsembleWitness ens → Bool) : Bool :=
  let env := Environment.fromArray cells.toArray (.empty F)
  (blocks ens caps).all (fun b => checkMask (b.flags env)) &&
    (WitnessGeneration.assembleCells? ens (header P env) ((blocks ens caps).map (·.occupied env))).any accept

theorem checkWith_iff (cells : Vector F (width ens caps)) (accept : EnsembleWitness ens → Bool) :
    let env := Environment.fromArray cells.toArray (.empty F)
    checkWith ens caps cells accept = true ↔
      (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      ∃ w, WitnessGeneration.assembleCells? ens (header P env) (rows ens caps env) = some w ∧
        accept w = true := by
  intro env
  simp only [env, checkWith, Bool.and_eq_true, List.all_eq_true, checkMask_iff, Block.flags_eq,
    Block.occupied_eq, rows, Option.any_eq_true]

variable [ComputableRingChar F] (free : LookupFree ens.tables)

/-- The indexed checker charges all occupied occurrences, even at weight zero. -/
def check (free : LookupFree ens.tables) (cells : Vector F (width ens caps)) : Bool :=
  checkWith ens caps cells (EnsembleCheck.ofLookupFree free).checkWitness

theorem check_iff (cells : Vector F (width ens caps)) :
    check ens caps free cells = true ↔ Accepts ens caps cells :=
  (checkWith_iff ..).trans (accepts_iff ens free caps cells).symm

end Clean.Air.Flat.SlotEnsemble
