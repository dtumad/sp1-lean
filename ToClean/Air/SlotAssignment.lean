module

public import ToClean.Air.SlotEnsemble

/-! # Packing a native ensemble into public slot capacities

The native table order and all physical cells determine the private assignment.
The public layout alone determines its size. Any native witness that fits can be
encoded, including occupied padding rows and entirely empty tables.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.SlotEnsemble
open Circuit EnsembleWiring

variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- Native rows at their installed physical width. -/
def contents (t : Table F) : List (Vector F t.component.width) :=
  t.table.attach.map fun r => ⟨r.val, t.uniform_width r.val r.property⟩

private theorem contents_arrays (t : Table F) : (contents t).map Vector.toArray = t.table := by
  simp [contents, List.map_map, Function.comp_def]

/-- Occupancy flags and physical vectors for a native table at this capacity. -/
def encoded (t : Table F) (cap : Nat) := TableSlots.pack cap (contents t)

/-- Consecutive field values of the padded tables, excluding the header. -/
def values (xs : List (Table F × Nat)) : List F :=
  xs.flatMap fun (t, cap) => (toElements (encoded t cap)).toList

private def entries (xs : List (Table F × Nat)) := xs.map fun (t, cap) => (t.component, cap)

private def room (xs : List (Table F × Nat)) := ∀ x ∈ xs, x.1.table.length ≤ x.2

private theorem packedBlock (t : Table F) (cap off : Nat) (env : Environment F)
    (fit : t.table.length ≤ cap) (read : Reads env off (toElements (encoded t cap)).toList) :
    let b : Block F := ⟨t.component, cap, off⟩
    (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1) ∧ b.rows env = t.table := by
  intro b
  have input : eval env b.input = encoded t cap := eval_input (Q := TableSlots.Input t.component.width cap) _ read
  have h : (contents t).length ≤ cap := by simpa [contents] using fit
  have mask : (Gadgets.PrefixMask.circuit cap).Spec (eval env b.input).1 := by
    rw [input]
    exact ⟨(contents t).length, h, fun _ => by simp [encoded, TableSlots.pack]⟩
  constructor
  · simpa only [circuit_norm] using mask
  · rw [b.rows_eq_opened env mask, input, encoded, TableSlots.opened_pack _ _ h, contents_arrays]

private theorem size_input (w n : Nat) : size (TableSlots.Input w n) = n * (1 + w) := by
  change n + n * w = n * (1 + w)
  simp [Nat.mul_add]

private theorem packedTables (xs : List (Table F × Nat)) (off : Nat) (env : Environment F)
    (fit : room xs) (read : Reads env off (values xs)) :
    let bs := layout off (entries xs)
    (∀ b ∈ bs, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1)) ∧
      bs.map (fun b => b.rows env) = xs.map (fun x => x.1.table) := by
  induction xs generalizing off with
  | nil => simp [entries, layout]
  | cons x xs ih =>
    obtain ⟨t, cap⟩ := x
    have hd := packedBlock t cap off env (fit _ List.mem_cons_self) (readLeft read)
    have rt := readRight (xs := (toElements (encoded t cap)).toList) (ys := values xs) read
    rw [Vector.length_toList, size_input] at rt
    have tl := ih _ (fun x hx => fit x (List.mem_cons_of_mem _ hx)) rt
    simp only [entries, List.map_cons, layout, List.forall_mem_cons, List.cons.injEq] at tl ⊢
    exact ⟨⟨hd.1, tl.1⟩, hd.2, tl.2⟩

/-- In-range native heights in registry order. This includes every occupied row,
even when its native interaction weights are all zero. -/
def Fits {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length) : Prop :=
  ∀ x ∈ w.tables.zip caps.toList, x.1.table.length ≤ x.2

instance {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length) : Decidable (Fits w caps) := by
  unfold Fits
  infer_instance

/-- Numeric assignment for the public header and the private padded table blocks. -/
def assignment {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length) : Array F :=
  ((toElements w.publicInput).toList ++ values (w.tables.zip caps.toList)).toArray

private theorem take_tables {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length) :
    (w.tables.zip caps.toList).map Prod.fst = w.tables := by
  simp [List.map_fst_zip, w.same_length]

private theorem registry {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length) :
    entries (w.tables.zip caps.toList) = ens.tables.zip caps.toList := by
  calc
    _ = (w.tables.map Table.component).zip caps.toList := by simp [entries, List.zip_map_left, Prod.map]
    _ = _ := congrArg (fun ts => ts.zip caps.toList) w.tables_map_component

private theorem reads_block (xs : List (Table F × Nat)) (off i : Nat) (env : Environment F)
    (read : Reads env off (values xs)) {b : Block F} {t : Table F} {cap : Nat}
    (atBlock : (layout off (entries xs))[i]? = some b) (atTable : xs[i]? = some (t,cap)) :
    Reads env b.offset (toElements (encoded t cap)).toList := by
  induction xs generalizing i off with
  | nil => simp at atTable
  | cons x tail ih =>
    obtain ⟨head,n⟩ := x
    change Reads env off ((toElements (encoded head n)).toList ++ values tail) at read
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at atTable
      obtain ⟨rfl,rfl⟩ := atTable
      change some (⟨head.component,n,off⟩ : Block F) = some b at atBlock
      cases Option.some.inj atBlock
      exact readLeft read
    | succ i =>
      have next := readRight read
      rw [Vector.length_toList,size_input] at next
      exact ih _ _ next atBlock atTable

/-- Reopen a particular verifier block from the complete packed assignment at its actual
registry offset. The local encoding includes the original capacity, flags and every row cell. -/
theorem reads_assignment_block {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length)
    {i : Nat} {b : Block F} {t : Table F} {cap : Nat} (atBlock : (blocks ens caps)[i]? = some b)
    (atTable : (w.tables.zip caps.toList)[i]? = some (t,cap)) :
    Reads (Environment.fromArray (assignment w caps) (.empty F)) b.offset (toElements (encoded t cap)).toList := by
  let env := Environment.fromArray (assignment w caps) (.empty F)
  have read : Reads env 0 ((toElements w.publicInput).toList ++ values (w.tables.zip caps.toList)) := by
    intro j hj
    simp [env,assignment,List.getElem?_eq_getElem hj]
  have tail := readRight read
  rw [Vector.length_toList,Nat.zero_add] at tail
  change (layout (size P) (ens.tables.zip caps.toList))[i]? = _ at atBlock
  rw [← registry w caps] at atBlock
  exact reads_block _ _ _ env tail atBlock atTable

private theorem values_length (xs : List (Table F × Nat)) (off : Nat) :
    (values xs).length = ((layout off (entries xs)).map fun b => b.capacity * (1 + b.component.width)).sum := by
  induction xs generalizing off with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t, cap⟩
    simpa only [values, List.flatMap_cons, List.length_append, Vector.length_toList, entries, List.map_cons,
      layout, List.sum_cons, size_input] using congrArg (cap * (1 + t.component.width) + ·) (ih (off + cap * (1 + t.component.width)))

theorem assignment_size {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length) :
    (assignment w caps).size = width ens caps := by
  simp only [assignment, List.size_toArray, List.length_append, Vector.length_toList,
    values_length _ (size P), width, blocks, registry]

/-- Reopen an honest assignment at the verifier's capacities to recover precisely
the original header and native physical arrays. -/
theorem opens_assignment {ens : Ensemble F P} (w : EnsembleWitness ens) (caps : Vector Nat ens.tables.length)
    (fit : Fits w caps) :
    let env := Environment.fromArray (assignment w caps) (.empty F)
    header P env = w.publicInput ∧ rows ens caps env = w.tables.map Table.table ∧
      ∀ b ∈ blocks ens caps, (Gadgets.PrefixMask.circuit b.capacity).Spec (eval env b.input.1) := by
  intro env
  have read : Reads env 0 ((toElements w.publicInput).toList ++ values (w.tables.zip caps.toList)) := by
    intro i hi
    simp [env, assignment, List.getElem?_eq_getElem hi]
  have hd := eval_input (Q := fields (size P)) (toElements w.publicInput) (readLeft read)
  have tail := readRight (xs := (toElements w.publicInput).toList) (ys := values (w.tables.zip caps.toList)) read
  rw [Vector.length_toList, Nat.zero_add] at tail
  have blockFacts := packedTables _ _ env fit tail
  rw [registry] at blockFacts
  refine ⟨?_, ?_, blockFacts.1⟩
  · simp only [header, hd, ProvableType.fromElements_toElements]
  · change (layout (size P) _).map _ = _
    rw [blockFacts.2]
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Table.table) (take_tables w caps)

/-- For a native witness fitting the public capacities, its packed assignment is
accepted exactly when the original native checker accepts. -/
theorem accepts_assignment_iff [ComputableRingChar F] {ens : Ensemble F P} (w : EnsembleWitness ens)
    (free : LookupFree ens.tables) (caps : Vector Nat ens.tables.length) (fit : Fits w caps) :
    Accepts ens caps ⟨assignment w caps, assignment_size w caps⟩ ↔
      (EnsembleCheck.ofLookupFree free).checkWitness w = true := by
  obtain ⟨head, cells, mask⟩ := opens_assignment w caps fit
  have eqv := accepts_iff ens free caps ⟨assignment w caps, assignment_size w caps⟩
  dsimp only at eqv
  rw [eqv, and_iff_right mask, head, cells, WitnessGeneration.assembleCells?_of_witness]
  simp

end Clean.Air.Flat.SlotEnsemble
