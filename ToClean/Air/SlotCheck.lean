module

public import ToClean.Air.SlotEnsemble

/-! # Executable checks at public slot capacities

A field-only opening can be checked by reassembling just its occupied rows and
using the indexed native checker. Verify the masks before discarding vacant
slots, so a gap in a prefix cannot be hidden by compacting its rows.
-/

@[expose] public section

open Clean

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
