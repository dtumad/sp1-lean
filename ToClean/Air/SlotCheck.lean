module

public import ToClean.Air.SlotEnsemble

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
    exact ⟨_, by simpa [Gadgets.PrefixMask.length] using List.countP_le_length (p := fun x : F => x == 1) (l := flags.toList), mask⟩
  · rintro ⟨k, room, flagsAt⟩
    rw [Gadgets.PrefixMask.count_eq flags room flagsAt]
    exact flagsAt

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

/-- Check occupancy and row equations without imposing any channel balance.
The supplied row equations may include coefficients read from the opening. -/
def Block.checkRows (b : Block F) (env : Environment F) (es : List (Expression F)) : Bool :=
  let data := b.values env
  checkMask data.1 && (TableSlots.opened data).all fun r =>
    let row := Environment.fromArray r.toArray (.empty F)
    es.all fun e => e.eval row == 0

theorem Block.checkRows_iff (b : Block F) (env : Environment F) (es : List (Expression F)) :
    b.checkRows env es = true ↔ (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1) ∧
      ∀ r ∈ b.rows env, ∀ e ∈ es, e.eval (.fromArray r (.empty F)) = 0 := by
  rw [checkRows, values_eq, Bool.and_eq_true, checkMask_iff]
  have mask : (eval env b.input).1 = eval env b.input.1 := by simp only [circuit_norm]
  rw [mask]
  refine and_congr_right fun valid => ?_
  rw [← mask] at valid
  rw [b.rows_eq_opened env valid]
  simp only [List.all_eq_true, List.forall_mem_map, beq_iff_eq]

theorem Block.checkRows_iff_checked (b : Block F) (env : Environment F) :
    b.checkRows env b.component.operations.constraints = true ↔ b.Checked env :=
  (b.checkRows_iff env _).trans (b.checked_iff env).symm

variable (ens : Ensemble F P) (caps : Vector Nat ens.tables.length)

/-- Recover the submitted header and physical arrays exactly once, then check the
reconstructed witness. Failure of the fixed-column or shape checks is fatal. -/
def checkWith (cells : Vector F (width ens caps)) (accept : EnsembleWitness ens → Bool) : Bool :=
  let env := Environment.fromArray cells.toArray (.empty F)
  (blocks ens caps).all (fun b => checkMask (eval env b.input.1)) &&
    (WitnessGeneration.assembleCells? ens (header P env) (rows ens caps env)).any accept

theorem checkWith_iff (cells : Vector F (width ens caps)) (accept : EnsembleWitness ens → Bool) :
    let env := Environment.fromArray cells.toArray (.empty F)
    checkWith ens caps cells accept = true ↔
      (∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      ∃ w, WitnessGeneration.assembleCells? ens (header P env) (rows ens caps env) = some w ∧
        accept w = true := by
  intro env
  simp only [env, checkWith, Bool.and_eq_true, List.all_eq_true, checkMask_iff, Option.any_eq_true]

variable [ComputableRingChar F] (free : LookupFree ens.tables)

/-- The indexed checker charges all occupied occurrences, even at weight zero. -/
def check (free : LookupFree ens.tables) (cells : Vector F (width ens caps)) : Bool :=
  checkWith ens caps cells (EnsembleCheck.ofLookupFree free).checkWitness

theorem check_iff (cells : Vector F (width ens caps)) :
    check ens caps free cells = true ↔ Accepts ens caps cells :=
  (checkWith_iff ..).trans (accepts_iff ens free caps cells).symm

end Clean.Air.Flat.SlotEnsemble
