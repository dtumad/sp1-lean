module

public import ToClean.Air.StaticReadCounts

/-! # Reconstructing a preallocated provider from weighted source records

An arithmetic backend can open a sequence of payloads and field weights. Every nonzero
entry must belong to the installed source. The native table is reconstructed by adding
each weight at its original eligible index. The theorem preserves each message balance,
including cancellation, repetitions and unused rows.
-/

@[expose] public section

namespace StaticTable
open Circuit Air.Flat

variable {F : Type} [FiniteField F] {Row : TypeMap} [ProvableType Row]

/-- Decode the original physical payload and count fields at offset zero. -/
def payloadPort (Row : TypeMap) [ProvableType Row] (env : Environment F) : Row F × F :=
  let r := valueFromOffset (ProvablePair (Entry Row) field) 0 env
  (r.1.payload,r.2)

/-- Exact original source order, retaining unused and duplicate physical rows. -/
def payloadPorts (Row : TypeMap) [ProvableType Row] (physical : Table F) : List (Row F × F) :=
  physical.table.map fun r => payloadPort Row (physical.environment r)

/-- Extracting port values from native cells preserves the complete target ledger,
including zero-weight occurrences, and authenticates each nonzero payload. -/
theorem payloadPorts_checked (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (physical : Table F) (same : physical.component = t.payloadComponent ch valid bound) (checked : physical.Constraints) :
    (∀ e ∈ payloadPorts Row physical, e.2 ≠ 0 → t.Spec e.1) ∧
      physical.interactionsWith ch.toRaw = (payloadPorts Row physical).map (fun e => ch.emittedValue e.2 e.1) := by
  constructor
  · intro e mem
    obtain ⟨r, present, rfl⟩ := List.mem_map.mp mem
    have assumptions : physical.Assumptions := by
      intro row _
      change physical.component.Assumptions _ _
      rw [same]
      trivial
    have sound := (physical.component.weakSoundness_of_no_guarantees (by rw [same]; rfl)
      (physical.circuitAssumptions_of_assumptions assumptions r present) (checked r present)).1
    rw [same] at sound
    exact sound
  · simp only [Table.interactionsWith, same, t.payload_emits ch valid bound, payloadPorts,
      ← List.map_eq_flatMap, List.map_map, Function.comp_def]
    rfl

/-- Assign a nonzero weight to its original eligible slot. The destination of a
zero weight is irrelevant, even when its payload is absent from the source. -/
def deposit (t : StaticTable F Row) (entry : Row F × F) (valid : entry.2 ≠ 0 → t.Spec entry.1) : Fin t.height :=
  if paid : entry.2 ≠ 0 then t.requestSlot entry.1 (valid paid) else ⟨0,t.height_pos⟩

private theorem deposit_fixed (t : StaticTable F Row) (entry : Row F × F) (valid : entry.2 ≠ 0 → t.Spec entry.1)
    (paid : entry.2 ≠ 0) : t.fixedEntry (t.deposit entry valid).val = ⟨entry.1,1⟩ := by
  simp only [deposit, dite_eq_left paid, requestSlot_fixed]

/-- Accumulate field weights without expanding them into lists of unit requests. -/
def weightedCounts (t : StaticTable F Row) (xs : List (Row F × F))
    (covered : ∀ x ∈ xs, x.2 ≠ 0 → t.Spec x.1) : Vector F t.height :=
  xs.attach.foldl (fun totals e =>
    let i := t.deposit e.val (covered _ e.property)
    totals.set i.val (totals[i] + e.val.2)) (Vector.replicate t.height 0)

private theorem weights_cons (t : StaticTable F Row) (x : Row F × F) (xs : List (Row F × F))
    (covered : ∀ e ∈ x :: xs, e.2 ≠ 0 → t.Spec e.1) (i : Fin t.height) :
    (t.weightedCounts (x :: xs) covered)[i] =
      (if i = t.deposit x (covered x List.mem_cons_self) then x.2 else 0) +
        (t.weightedCounts xs (fun e he => covered e (List.mem_cons_of_mem _ he)))[i] := by
  have atIndex {α : Type} (es : List α) (index : α → Fin t.height) (weight : α → F)
      (v : Vector F t.height) :
      (es.foldl (fun acc e => acc.set (index e).val (acc[index e] + weight e)) v)[i] =
      v[i] + (es.map fun e => if i = index e then weight e else 0).sum := by
    induction es generalizing v with
    | nil => simp
    | cons a as ih =>
      rw [List.foldl_cons, ih]
      by_cases h : i = index a
      · rw [h]; simp [add_assoc]
      · have ne : i.val ≠ (index a).val := fun eq => h (Fin.ext eq)
        simp [h, Vector.getElem_set_ne _ _ ne.symm]
  have zero : (Vector.replicate t.height (0 : F))[i] = 0 := Vector.getElem_replicate i.isLt
  simp only [weightedCounts, atIndex, zero, zero_add, List.attach_cons, List.map_cons,
    List.map_map, Function.comp_def, List.sum_cons]

private theorem eligible_counts (t : StaticTable F Row) (xs : List (Row F × F))
    (covered : ∀ e ∈ xs, e.2 ≠ 0 → t.Spec e.1) (i : Fin t.height) :
    (t.weightedCounts xs covered)[i] = 0 ∨ (t.fixedEntry i.val).eligible = 1 := by
  induction xs with
  | nil => exact Or.inl (by simp [weightedCounts])
  | cons x xs ih =>
    rw [weights_cons]
    by_cases same : i = t.deposit x (covered x List.mem_cons_self)
    · by_cases zero : x.2 = 0
      · simpa [zero, same] using ih (fun e he => covered e (List.mem_cons_of_mem _ he))
      · exact Or.inr (same ▸ congrArg Entry.eligible (t.deposit_fixed x _ zero))
    · simpa [same] using ih (fun e he => covered e (List.mem_cons_of_mem _ he))

private theorem balance_rows {n : Nat} (ch : Channel F Row) (payload : Fin n → Row F) (weights : Fin n → F) (key : Array F) :
    balanceOf (List.ofFn fun i => ch.emittedValue (weights i) (payload i)) key =
      ∑ i, if (toElements (payload i)).toArray = key then weights i else 0 := by
  let emit := fun i : Fin n => ch.emittedValue (weights i) (payload i)
  have physical : (List.finRange n).map emit = List.ofFn emit := by simp [List.finRange, Function.comp_def]
  change balanceOf (List.ofFn emit) key = _
  rw [← physical, ReaderCounts.balance_map]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply, emit,
    Channel.emittedValue, Interaction.signedMult]
  rfl

private theorem balance_counts (t : StaticTable F Row) (ch : Channel F Row) (xs : List (Row F × F))
    (covered : ∀ e ∈ xs, e.2 ≠ 0 → t.Spec e.1) (key : Array F) :
    (∑ i : Fin t.height, if (toElements (t.fixedEntry i.val).payload).toArray = key
      then (t.weightedCounts xs covered)[i] else 0) =
      balanceOf (xs.map fun e => ch.emittedValue e.2 e.1) key := by
  induction xs with
  | nil => simp [weightedCounts, balanceOf]
  | cons x xs ih =>
    rw [List.map_cons,balanceOf_cons,← ih (fun e he => covered e (List.mem_cons_of_mem _ he))]
    let dest := t.deposit x (covered x List.mem_cons_self)
    have distribute (i : Fin t.height) :
        (if (toElements (t.fixedEntry i.val).payload).toArray = key then (t.weightedCounts (x::xs) covered)[i] else 0) =
          (if i = dest then (if (toElements x.1).toArray = key then x.2 else 0) else 0) +
          (if (toElements (t.fixedEntry i.val).payload).toArray = key
            then (t.weightedCounts xs (fun e he => covered e (List.mem_cons_of_mem _ he)))[i] else 0) := by
      rw [weights_cons]
      by_cases zero : x.2 = 0
      · simp [zero]
      · by_cases same : i = dest
        · subst i
          simp only [dest, t.deposit_fixed x _ zero]
          split <;> simp
        · simp [dest] at same
          simp [dest, same]
    simp only [distribute, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Channel.emittedValue, Interaction.signedMult]
    rfl

/-- Construct the original provider at its native height and recover exactly the
submitted balance for every message. No range or positivity assumption is placed
on the nonzero field weights. -/
theorem weightedPayload_checked (t : StaticTable F Row) (ch : Channel F Row)
    (valid : ∀ r, t.Spec r → ∀ data, ch.Guarantees r data) (bound : t.height < UInt64.size)
    (xs : List (Row F × F)) (covered : ∀ e ∈ xs, e.2 ≠ 0 → t.Spec e.1) (data : ProverData F) :
    let table := t.buildPayload ch valid bound (fun i => (t.weightedCounts xs covered)[i]) data
    table.Constraints ∧ table.Guarantees ∧ (table.interactionsWith ch.toRaw).length = t.height ∧
      ∀ key, balanceOf (table.interactionsWith ch.toRaw) key =
        balanceOf (xs.map fun e => ch.emittedValue e.2 e.1) key := by
  intro table
  obtain ⟨checked,guarantees⟩ := t.buildPayload_valid ch valid bound _ data (t.eligible_counts xs covered)
  have emitted := t.buildPayload_interactions ch valid bound (fun i => (t.weightedCounts xs covered)[i]) data
  change table.Constraints ∧ table.Guarantees ∧ (table.interactionsWith ch.toRaw).length = t.height ∧ _
  refine ⟨checked,guarantees,emitted ▸ List.length_ofFn,fun key => ?_⟩
  rw [emitted, balance_rows]
  exact t.balance_counts ch xs covered key

end StaticTable
