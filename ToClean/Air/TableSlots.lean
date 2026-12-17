module

public import ToClean.Air.ChannelWiring
public import ToClean.Gadgets.PrefixMask
public import ToClean.Circuit.Guarded
public import ToClean.Air.MessageFilter

/-! # Physical row slots at a verifier-chosen capacity

The activity bit is a private input. An occupied slot enforces the component's
arithmetic assertions and emits its original messages and weights. In a vacant
slot any physical cell values are permitted and every signed weight is zero.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.TableSlots
open Circuit

variable {F : Type} [FiniteField F] {width : Nat}

/-- An activity field and the physical cells of one component row. -/
abbrev Slot (width : Nat) := ProvablePair field (fields width)

/-- Occupied slots must pass the native arithmetic row checks. -/
def row (width : Nat) (es : List (Expression F)) : FormalAssertion F (Slot width) where
  main input := Circuit.forEach (Vector.ofFn fun i : Fin es.length =>
    input.1 * RowConstraints.onRow input.2 es[i]) assertZero
  Spec input := input.1 ≠ 0 → (RowConstraints.assertions width es).Spec input.2
  soundness := by
    circuit_proof_start
    subst input
    intro active e mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact (mul_eq_zero.mp (by simpa only [circuit_norm, RowConstraints.eval_onRow] using h_holds ⟨i, hi⟩)).resolve_left active
  completeness := by
    circuit_proof_start
    subst input
    intro i
    by_cases off : Expression.eval env.toEnvironment input_var.1 = 0
    · simp [circuit_norm, off]
    · exact mul_eq_zero_of_right _ (by
        simpa only [circuit_norm, RowConstraints.eval_onRow] using h_spec off _ (List.getElem_mem i.isLt))

/-- Public row capacity and width determine the layout of the private flags and cells. -/
abbrev Input (width capacity : Nat) := ProvablePair (fields capacity) (ProvableVector (fields width) capacity)

/-- A whole block opens a prefix of physical rows. Cells after that prefix carry
no constraints. Raw lookups are a separate obligation of the component. -/
def block (width capacity : Nat) (es : List (Expression F)) : FormalAssertion F (Input width capacity) where
  main input := do
    assertion (Gadgets.PrefixMask.circuit capacity) input.1
    Circuit.forEach (Vector.ofFn fun i : Fin capacity => (input.1[i], input.2[i])) fun slot =>
      assertion (row width es) slot
  Spec input := ∃ k ≤ capacity, (∀ i : Fin capacity, input.1[i] = if i.val < k then 1 else 0) ∧
    ∀ i : Fin capacity, i.val < k → (RowConstraints.assertions width es).Spec input.2[i]
  soundness := by
    circuit_proof_start [Gadgets.PrefixMask.circuit, row]
    subst input
    obtain ⟨⟨k, hk, mask⟩, occupied⟩ := h_holds
    refine ⟨k, hk, mask, ?_⟩
    intro i inside
    have flag := mask i
    simp only [inside, ↓reduceIte] at flag
    simpa only [circuit_norm] using occupied i (flag ▸ one_ne_zero)
  completeness := by
    circuit_proof_start [Gadgets.PrefixMask.circuit, row]
    subst input
    obtain ⟨k, hk, mask, occupied⟩ := h_spec
    refine ⟨⟨k, hk, mask⟩, ?_⟩
    intro i
    have flag := mask i
    by_cases inside : i.val < k
    · simp only [inside, ↓reduceIte] at flag
      intro _
      simpa only [circuit_norm] using occupied i inside
    · simp only [inside, ↓reduceIte] at flag
      exact fun active => (active flag).elim

/-- Every original occurrence retains its position. The activity field comes from
the same slot as the physical cells used by the row equations. -/
def ledger (ops : Operations F) (slot : Var (Slot width) F) : List (AbstractInteraction F) :=
  (ChannelWiring.row ops slot.2).map (AbstractInteraction.guard slot.1)

/-- An occupied slot emits the original complete row ledger in its original order. -/
theorem eval_ledger_one (ops : Operations F) (slot : Var (Slot width) F) (env : Environment F)
    (data : ProverData F) (active : env slot.1 = 1) :
    ((ledger ops slot).map (AbstractInteraction.eval env)) =
      ops.interactionValues (.fromArray (eval env slot.2).toArray data) := by
  rw [← ChannelWiring.eval_row ops slot.2 env data]
  simp [ledger, List.map_map, Function.comp_def, AbstractInteraction.eval_guard, active]

/-- Even nonzero cells in a vacant slot contribute zero to every message of every channel. -/
theorem balance_ledger_zero (ops : Operations F) (slot : Var (Slot width) F) (env : Environment F)
    (inactive : env slot.1 = 0) (channel : String) (key : Array F) :
    balanceOf ((((ledger ops slot).map (AbstractInteraction.eval env)).filter
      fun i => i.channel.name == channel)) key = 0 := by
  unfold ledger
  generalize ChannelWiring.row ops slot.2 = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases dir : i.direction <;>
      by_cases hit : i.channel.name = channel <;>
      simp [AbstractInteraction.eval, AbstractInteraction.guard, circuit_norm, inactive,
        hit, dir, balanceOf_cons, Interaction.signedMult] at ih ⊢ <;> simp [ih]

/-- Count occupied physical rows without interpreting a possibly wrapped field sum. -/
def height {capacity : Nat} (input : Input width capacity F) : Nat :=
  input.1.toList.countP (· == 1)

/-- Physical cells recovered from a valid initial segment. -/
def opened {capacity : Nat} (input : Input width capacity F) : List (Vector F width) :=
  input.2.toList.take (height input)

theorem height_eq {capacity k : Nat} (input : Input width capacity F) (hk : k ≤ capacity)
    (mask : ∀ i : Fin capacity, input.1[i] = if i.val < k then 1 else 0) :
    height input = k := by
  exact Gadgets.PrefixMask.count_eq input.1 hk mask

private theorem filter_indices (n k : Nat) :
    (List.finRange n).filter (fun i => decide (i.val < k)) = (List.finRange n).take k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp [List.finRange_succ, List.filter_map, Function.comp_def, ih]

/-- Masking the slots and removing the vacant suffix gives exactly the same
ordered physical rows. Equal occupied rows retain their individual positions. -/
theorem select_eq_opened {capacity : Nat} (input : Input width capacity F)
    (prefixMask : (Gadgets.PrefixMask.circuit capacity).Spec input.1) :
    (((List.finRange capacity).filter fun i => input.1[i] == 1).map fun i => input.2[i]) = opened input := by
  obtain ⟨k, room, mask⟩ := prefixMask
  have chosen (i : Fin capacity) : (input.1[i] == 1) = decide (i.val < k) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, mask i]
    by_cases h : i.val < k <;> simp [h]
  simp_rw [chosen]
  rw [filter_indices, opened, height_eq input room mask, List.map_take]
  congr 1
  apply List.ext_getElem <;> simp

/-- An arbitrary assignment accepted by the row block has a canonical height and
satisfies exactly the native equations on the recovered initial segment. -/
theorem block_iff {capacity : Nat} (es : List (Expression F)) (input : Input width capacity F) :
    (block width capacity es).Spec input ↔ (Gadgets.PrefixMask.circuit capacity).Spec input.1 ∧
      ∀ r ∈ opened input, (RowConstraints.assertions width es).Spec r := by
  constructor
  · rintro ⟨k, room, mask, allRows⟩
    refine ⟨⟨k, room, mask⟩, ?_⟩
    intro r mem
    rw [opened, height_eq input room mask] at mem
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp mem
    have ltK : i < k := lt_of_lt_of_le bound (List.length_take_le ..)
    have ltCapacity : i < capacity := lt_of_lt_of_le ltK room
    simpa using allRows ⟨i, ltCapacity⟩ ltK
  · rintro ⟨⟨k, room, mask⟩, rows⟩
    refine ⟨k, room, mask, ?_⟩
    intro i inside
    apply rows
    rw [opened, height_eq input room mask]
    have h : i.val < (input.2.toList.take k).length := by simp [inside, i.isLt]
    simpa using List.getElem_mem h

/-- Place any bounded sequence of native rows in a fixed-capacity block. -/
def pack (capacity : Nat) (rows : List (Vector F width)) : Input width capacity F :=
  (Vector.ofFn fun i => if i.val < rows.length then 1 else 0,
   Vector.ofFn fun i => rows[i.val]?.getD (Vector.replicate width 0))

theorem opened_pack (capacity : Nat) (rows : List (Vector F width)) (room : rows.length ≤ capacity) :
    opened (pack capacity rows) = rows := by
  have mask (i : Fin capacity) : (pack capacity rows).1[i] = if i.val < rows.length then 1 else 0 := by
    simp [pack]
  rw [opened, height_eq _ room mask]
  apply List.ext_getElem
  · simp [room]
  · intro i _ hi
    simp [pack, hi]

/-- For every fitting sequence, the block checks precisely its original row equations. -/
theorem pack_iff (capacity : Nat) (rows : List (Vector F width)) (room : rows.length ≤ capacity)
    (es : List (Expression F)) :
    (block width capacity es).Spec (pack capacity rows) ↔
      ∀ r ∈ rows, (RowConstraints.assertions width es).Spec r := by
  constructor
  · rintro ⟨k, _, mask, checked⟩ r mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    let j : Fin capacity := ⟨i, lt_of_lt_of_le hi room⟩
    have selected := mask j
    have active : i < k := by
      by_contra h
      simp [pack, j, hi, h] at selected
    simpa [pack, j, hi] using checked j active
  · intro valid
    refine ⟨rows.length, room, fun i => ?_, fun i hi => ?_⟩
    · simp [pack]
    · simpa [pack, hi] using valid _ (List.getElem_mem hi)

/-- Pack the original physical cells at a public row width and capacity. -/
def packCells (width capacity : Nat) (cells : List (Array F)) : Input width capacity F :=
  pack capacity (cells.map (rowPrefix width))

/-- A block of the installed width enforces exactly the constraints of a lookup-free table.
The table keeps its original prover data and every occupied row, including native padding. -/
theorem packCells_iff (t : Table F) (width capacity : Nat) (es : List (Expression F))
    (size_eq : t.component.width = width) (fits : t.length ≤ capacity)
    (equations : t.component.operations.constraints = es) (free : t.component.operations.lookups = []) :
    (block width capacity es).Spec (packCells width capacity t.table) ↔ t.Constraints := by
  rw [packCells, pack_iff _ _ (by simpa only [List.length_map] using fits)]
  simp only [List.forall_mem_map, Table.Constraints]
  apply forall₂_congr
  intro row mem
  have size := (t.uniform_width row mem).trans size_eq
  have original : (rowPrefix width row).toArray = row := by
    apply Array.ext
    · simpa using size.symm
    · intro i hi hj
      simp [rowPrefix, hj]
  change (∀ e ∈ es, e.eval (.fromArray (rowPrefix width row).toArray (.empty F)) = 0) ↔ _
  rw [original]
  simp only [Operations.ConstraintsHold, equations, free, List.not_mem_nil, false_implies, implies_true, and_true]
  exact forall₂_congr fun e _ => by rw [Expression.eval_congr (env := Environment.fromArray row (.empty F))
    (env' := t.environment row) rfl e]

/-- Balance at any public slot capacity agrees with the native ledger of exactly
the occupied rows. This equality composes by addition across arbitrary components. -/
theorem balance_slots (ops : Operations F) (slots : List (Var (Slot width) F))
    (env : Environment F) (data : ProverData F) (channel : String) (key : Array F)
    (binary : ∀ s ∈ slots, IsBool (env s.1)) :
    balanceOf (((slots.flatMap (ledger ops)).map (AbstractInteraction.eval env)).filter
      fun i => i.channel.name == channel) key =
    balanceOf (((slots.filter fun s => env s.1 == 1).flatMap fun s =>
      ops.interactionValues (.fromArray (eval env s.2).toArray data)).filter
      fun i => i.channel.name == channel) key := by
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    have tail := ih (fun t ht => binary t (List.mem_cons_of_mem _ ht))
    rcases binary s List.mem_cons_self with off | on
    · simp only [List.flatMap_cons, List.map_append, List.filter_append, balanceOf_append,
        balance_ledger_zero ops s env off channel key, zero_add, List.filter_cons, off, beq_iff_eq,
        zero_ne_one, ↓reduceIte, tail]
    · simp [on, eval_ledger_one ops s env data on, balanceOf_append, tail]

end Clean.Air.Flat.TableSlots
