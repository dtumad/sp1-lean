module

public import Clean.Air.FlatComponent

/-! # Decoding typed fixed cells

Clean exposes fixed-cell agreement but lacks a reusable decoding lemma for a typed fixed payload
followed by private or multiplicity cells. This addition recovers the verifier-fixed prefix
independently of the remaining input.

Replace these lemmas when Clean relates typed prefix equality to fixed-cell agreement
in both directions for arbitrary suffixes, including private cells and multiplicities.
-/

@[expose] public section

namespace Clean.Air.Flat.WitnessGeneration

variable {F : Type}

/-- Reuse the symbolic fixed-input program. Clean asks for it at each
physical row. Cache the emitted cells and steps for the empty initial
state. A program composed with earlier steps still sees those steps. -/
def PreallocatedMode.shareIndex {Input : TypeMap} [ProvableType Input]
    (mode : PreallocatedMode F Input) : PreallocatedMode F Input :=
  let symbolic := Thunk.mk fun _ => mode.input .idx #[]
  { mode with input := fun i steps => match i with
      | .idx => if steps.isEmpty then symbolic.get else mode.input .idx steps
      | other => mode.input other steps }

/-- Sharing preserves the whole mode, including its routing and witness IR. -/
theorem PreallocatedMode.shareIndex_eq {Input : TypeMap} [ProvableType Input]
    (mode : PreallocatedMode F Input) : mode.shareIndex = mode := by
  have same : mode.shareIndex.input = mode.input := by
    funext i steps
    cases i <;> try rfl
    simp only [shareIndex]
    split
    · next empty => rw [Array.isEmpty_iff.mp empty]; rfl
    · rfl
  exact congrArg (fun f => { mode with input := f }) same

variable [FiniteField F]
variable {Row : TypeMap} [ProvableType Row]

variable {Suffix : TypeMap} [ProvableType Suffix]

/-- Place a typed public prefix before any row-local private and multiplicity cells. -/
def fixedPrefix (row : Witgen.M F (Row (Clean.FExpr F))) (suffix : Suffix (Cell F)) :
    Witgen.M F (ProvablePair Row Suffix (Cell F)) := do
  let value ← row
  return (fromElements ((toElements value).map .fixed), suffix)

/-- Fixed-cell agreement recovers the full prefix even when private cells share its row. -/
theorem PreallocatedMode.FixedAt.typed_prefix
    {mode : PreallocatedMode F (ProvablePair Row Suffix)}
    {row : Witgen.M F (Row (Clean.FExpr F))} {i : UInt64}
    {suffix : Suffix (Cell F)} {input : ProvablePair Row Suffix F}
    (program : mode.input .idx #[] = fixedPrefix row suffix #[])
    (fixed : mode.FixedAt i input) : input.1 = row.evalRow i := by
  simp only [PreallocatedMode.FixedAt, program, fixedPrefix,
    Witgen.M.bind_def, Witgen.M.pure_def, toElements, Vector.toList_append, Vector.toList_map,
    ProvableType.toElements_fromElements, List.forall₂_iff_get] at fixed
  have h : toElements input.1 = toElements (row.evalRow i) := by
    ext j hj
    simpa [List.getElem_append_left, hj, Witgen.M.evalRow, Witgen.eval,
      Cell.FixedMatches, ProvableType.toElements_fromElements, circuit_norm]
      using fixed.2 j (by simp; omega) (by simp; omega)
  simpa [ProvableType.fromElements_toElements] using congrArg (fromElements (M := Row)) h

/-- Conversely, evaluating the public prefix provides all required fixed cells. Any values
can populate the suffix when the program declares its cells private or multiplicity. -/
theorem PreallocatedMode.fixedAt_of_typed_prefix
    {mode : PreallocatedMode F (ProvablePair Row Suffix)}
    {row : Witgen.M F (Row (Clean.FExpr F))} {i : UInt64}
    {suffix : Suffix (Cell F)} (value : Suffix F)
    (program : mode.input .idx #[] = fixedPrefix row suffix #[])
    (privateCells : ∀ cell ∈ (toElements suffix).toList, cell.isFixed = false) :
    mode.FixedAt i (row.evalRow i, value) := by
  simp only [PreallocatedMode.FixedAt, program, fixedPrefix, Witgen.M.bind_def, Witgen.M.pure_def,
    toElements, ProvableType.toElements_fromElements, Vector.toList_append, Vector.toList_map]
  apply List.rel_append
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, ?_⟩
    intro j left right
    simp [Witgen.M.evalRow, Witgen.eval, Cell.FixedMatches, ProvableType.toElements_fromElements, circuit_norm]
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, ?_⟩
    intro j left right
    have privateCell := privateCells _ (List.getElem_mem left)
    cases eq : (toElements suffix).toList[j] <;> simp [eq, Cell.isFixed, Cell.FixedMatches] at *

/-- Supply row-local private expressions before a generator-owned multiplicity. -/
def privateWithMultiplicity {Private : TypeMap} [ProvableType Private]
    (cells : Vector (Clean.FExpr F) (size Private)) : ProvablePair Private field (Cell F) :=
  (fromElements (cells.map .witness), .multiplicity)

omit [FiniteField F] in
/-- Private expressions and the generator-owned count impose no fixed value on the suffix. -/
theorem privateWithMultiplicity_unfixed {Private : TypeMap} [ProvableType Private]
    (cells : Vector (Clean.FExpr F) (size Private)) :
    ∀ c ∈ (toElements (M := ProvablePair Private field) (privateWithMultiplicity cells)).toList, c.isFixed = false := by
  intro c member
  change c ∈ (Vector.append (toElements (M := Private) (fromElements (cells.map Cell.witness)))
    (#v[Cell.multiplicity] : Vector (Cell F) 1)).toList at member
  rw [ProvableType.toElements_fromElements] at member
  have cat : ((cells.map Cell.witness).append (#v[Cell.multiplicity] : Vector (Cell F) 1)).toList =
      (cells.map Cell.witness).toList ++ [.multiplicity] := Vector.toList_append ..
  rw [cat, Vector.toList_map] at member
  rcases List.mem_append.mp member with ptr | count
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ptr
    rfl
  · exact List.mem_singleton.mp count ▸ rfl

/-- A typed fixed payload paired with the generator-owned multiplicity cell. -/
def fixedWithMultiplicity (row : Witgen.M F (Row (Clean.FExpr F))) :
    Witgen.M F (ProvablePair Row field (Cell F)) := fixedPrefix row (.multiplicity : Cell F)

/-- Recover the public payload of a counted fixed provider. -/
theorem PreallocatedMode.FixedAt.input_prefix
    {mode : PreallocatedMode F (ProvablePair Row field)}
    {row : Witgen.M F (Row (Clean.FExpr F))} {i : UInt64} {input : ProvablePair Row field F}
    (program : mode.input .idx #[] = fixedWithMultiplicity row #[]) (fixed : mode.FixedAt i input) :
    input.1 = row.evalRow i := fixed.typed_prefix program

end Clean.Air.Flat.WitnessGeneration
