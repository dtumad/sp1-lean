module

public import ToClean.Air.ChannelWiring

/-! # One row-major assignment for an ensemble's channel constraints

The verifier reads the public prefix. Each installed component then reads consecutive
rows of its own width. The circuit wiring is determined by the ensemble and physical
heights before a field value is supplied. The ordering theorem compares its complete
ledger with Clean's native ensemble witness.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.EnsembleWiring
open Circuit
variable {F : Type} [FiniteField F] {P : TypeMap} [ProvableType P]

/-- All occurrences of one component at consecutive row offsets. -/
def table (ops : Operations F) (width : Nat) : Nat → Nat → List (AbstractInteraction F)
  | 0, _ => []
  | height + 1, offset => ChannelWiring.row ops (varFromOffset (fields width) offset) ++
    table ops width height (offset + width)

/-- Append tables at offsets determined by their declared heights and physical widths. -/
def tables (offset : Nat) : List (Component F × Nat) → List (AbstractInteraction F)
  | [] => []
  | (c, h) :: rest => table c.operations c.width h offset ++ tables (offset + h * c.width) rest

/-- Wire the verifier and every physical table. Heights are indexed by the verifier's registry. -/
def ledger (ens : Ensemble F P) (heights : Vector Nat ens.tables.length) : List (AbstractInteraction F) :=
  ChannelWiring.row ens.verifierOperations (varFromOffset (fields (size P)) 0) ++
    tables (size P) (ens.tables.zip heights.toList)

/-- Row-major numeric assignment for the public header and all physical cells. -/
def assignment {ens : Ensemble F P} (w : EnsembleWitness ens) : Array F :=
  ((toElements w.publicInput).toList ++ w.tables.flatMap (fun t => t.table.flatMap Array.toList)).toArray

/-- Heights of the physical witness in verifier registry order. -/
def heights {ens : Ensemble F P} (w : EnsembleWitness ens) : Vector Nat ens.tables.length :=
  ⟨w.heights.toArray, by simp [EnsembleWitness.heights, w.same_length]⟩

/-- Consecutive physical cells starting at an offset in a shared assignment. -/
def Reads (env : Environment F) (off : Nat) (values : List F) : Prop :=
  ∀ i (bound : i < values.length), env.get (off + i) = values[i]

omit [FiniteField F] in
theorem readLeft {env : Environment F} {off : Nat} {xs ys : List F}
    (h : Reads env off (xs ++ ys)) : Reads env off xs := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem_append_left hi)

omit [FiniteField F] in
theorem readRight {env : Environment F} {off : Nat} {xs ys : List F}
    (h : Reads env off (xs ++ ys)) : Reads env (off + xs.length) ys := by
  intro i hi
  rw [Nat.add_assoc]
  refine (h (xs.length + i) (by simp [hi])).trans ?_
  rw [List.getElem_append_right (Nat.le_add_right ..)]
  simp

/-- Reading a whole provable input block recovers its original typed value. -/
theorem eval_input {Q : TypeMap} [ProvableType Q] {env : Environment F} {off : Nat} (input : Q F)
    (read : Reads env off (toElements input).toList) :
    eval env (varFromOffset Q off : Var Q F) = input := by
  rw [ProvableType.Clean.eval_varFromOffset, ← ProvableType.fromElements_toElements input]
  apply congrArg fromElements
  ext i hi
  rw [Vector.getElem_mapRange]
  exact (read i (by simpa using hi)).trans (Vector.getElem_toList _)

private theorem eval_vars {env : Environment F} {off width : Nat} (cells : Vector F width)
    (read : Reads env off cells.toList) :
    eval env (varFromOffset (fields width) off : Var (fields width) F) = cells :=
  eval_input (Q := fields width) cells read

private theorem eval_table (ops : Operations F) (width : Nat) (env : Environment F) (data : ProverData F)
    (rows : List (Array F)) (off : Nat) (shape : ∀ r ∈ rows, r.size = width)
    (read : Reads env off (rows.flatMap Array.toList)) :
    ((table ops width rows.length off).map (AbstractInteraction.eval env)) =
      rows.flatMap fun r => ops.interactionValues (.fromArray r data) := by
  induction rows generalizing off with
  | nil => rfl
  | cons r rs ih =>
    have headWidth := shape r (List.mem_cons_self ..)
    have first := eval_vars (⟨r, headWidth⟩ : Vector F width) (readLeft read)
    have tail : Reads env (off + width) (rs.flatMap Array.toList) := by
      simpa [headWidth] using readRight (xs := r.toList) (ys := rs.flatMap Array.toList) read
    simp only [List.length_cons, table, List.map_append, List.flatMap_cons, ChannelWiring.eval_row _ _ _ data,
      first, ih (off + width) (fun r hr => shape r (List.mem_cons_of_mem _ hr)) tail]

private theorem cells_length (t : Table F) :
    (t.table.flatMap Array.toList).length = t.table.length * t.component.width := by
  rw [List.length_flatMap]
  have same : t.table.map (fun r => r.toList.length) = List.replicate t.table.length t.component.width := by
    apply List.ext_getElem <;> simp [t.uniform_width]
  simp_all

private theorem eval_tables (env : Environment F) (ts : List (Table F)) (off : Nat)
    (read : Reads env off (ts.flatMap (fun t => t.table.flatMap Array.toList))) :
    (tables off (ts.map (fun t => (t.component, t.table.length)))).map (AbstractInteraction.eval env) =
      ts.flatMap Table.interactions := by
  induction ts generalizing off with
  | nil => rfl
  | cons t ts ih =>
    have tail := readRight (xs := t.table.flatMap Array.toList) (ys := ts.flatMap _) read
    rw [cells_length] at tail
    simp only [List.map_cons, tables, List.map_append, List.flatMap_cons, Table.interactions,
      eval_table _ _ _ t.data _ _ t.uniform_width (readLeft read), Table.environment, ih _ tail]

/-- Every symbolic occurrence evaluates to the native occurrence at that position,
including public verifier traffic, inactive rows and repeated payloads. -/
theorem eval_ledger {ens : Ensemble F P} (w : EnsembleWitness ens) (data : ProverData F) :
    (ledger ens (heights w)).map (AbstractInteraction.eval (.fromArray (assignment w) data)) =
      w.interactions := by
  let env := Environment.fromArray (assignment w) data
  have read : Reads env 0 ((toElements w.publicInput).toList ++ w.tables.flatMap
      (fun t => t.table.flatMap Array.toList)) := by
    intro i hi
    simp [env, assignment, List.getElem?_eq_getElem hi]
  have first := eval_vars (toElements w.publicInput) (readLeft read)
  have tail := readRight (xs := (toElements w.publicInput).toList) (ys := w.tables.flatMap _) read
  have registry : ens.tables.zip (heights w).toList = w.tables.map (fun t => (t.component, t.table.length)) := by
    change ens.tables.zip w.heights = _
    unfold EnsembleWitness.heights
    rw [← w.tables_map_component, List.zip_map']
  change (ledger ens (heights w)).map (AbstractInteraction.eval env) = _
  simp only [ledger, List.map_append, registry, ChannelWiring.eval_row _ _ _ w.data, first,
    EnsembleWitness.interactions]
  congr 1
  exact eval_tables env w.tables _ (by simpa using tail)

/-- Assignment width for a verifier header followed by the cells of all tables. -/
def width (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) : Nat :=
  size P + ((ens.tables.zip hs.toList).map (fun (c, h) => h * c.width)).sum

theorem assignment_size {ens : Ensemble F P} (w : EnsembleWitness ens) :
    (assignment w).size = width ens (heights w) := by
  unfold width assignment
  change _ = size P + ((ens.tables.zip w.heights).map _).sum
  rw [← w.tables_map_component]
  simp only [EnsembleWitness.heights, List.zip_map', List.map_map, Function.comp_def, List.size_toArray,
    List.length_append, Vector.length_toList]
  rw [List.length_flatMap]
  simp only [cells_length]

/-- Compile a registered channel's entire balance assertion against the one row-major input. -/
def channel? (ens : Ensemble F P) (hs : Vector Nat ens.tables.length) (ch : RawChannel F) :=
  ChannelWiring.forChannel? (width ens hs) ch (ledger ens hs)

/-- The compiler includes every occurrence of the selected channel with its original
width. The verifier and physical tables share the sole assignment. -/
theorem channel_iff {ens : Ensemble F P} (w : EnsembleWitness ens) (ch : RawChannel F)
    (registered : ch ∈ ens.channels) :
    (∃ c, channel? ens (heights w) ch = some c ∧ c.Spec ⟨assignment w, assignment_size w⟩) ↔
      LogUpBalanced (w.interactionsWith ch) := by
  rw [channel?, ChannelWiring.forChannel?_iff]
  let env := Environment.fromArray (assignment w) (.empty F)
  have values := eval_ledger w (.empty F)
  change (∀ i ∈ (ledger ens (heights w)).filter (fun i => i.channel.name == ch.name), i.channel.arity = ch.arity) ∧ LogUpBalanced
    (((ledger ens (heights w)).map (AbstractInteraction.eval env)).filter _) ↔ _
  rw [values, ← w.interactionsWith_eq_filter_name registered]
  apply and_iff_right
  intro i used
  obtain ⟨present, name⟩ := List.mem_filter.mp used
  have routed : i.eval env ∈ w.interactionsWith ch := by
    rw [w.interactionsWith_eq_filter_name registered, ← values]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, present, rfl⟩, name⟩
  exact congrArg RawChannel.arity (EnsembleWitness.channel_eq_of_mem_interactionsWith routed)

/-- Exact native LogUp balance of an ensemble is the conjunction of the wired
channel assertions. Width checks are derived from the installed registry. -/
theorem allChannels_iff [ComputableRingChar F] {ens : Ensemble F P} (w : EnsembleWitness ens) :
    (∀ ch ∈ ens.channels, ∃ c, channel? ens (heights w) ch = some c ∧
      c.Spec ⟨assignment w, assignment_size w⟩) ↔ w.Balanced .logUp :=
  forall₂_congr fun ch registered => channel_iff w ch registered

/-- Height capacity, row assertions and channel assertions on the same physical witness. -/
def Holds [ComputableRingChar F] {ens : Ensemble F P} (description : EnsembleCheck ens)
    (w : EnsembleWitness ens) : Prop :=
  ens.interactionsFit .logUp w.heights ∧ RowConstraints.AllRows description w ∧
    ∀ ch ∈ ens.channels, ∃ c, channel? ens (heights w) ch = some c ∧
      c.Spec ⟨assignment w, assignment_size w⟩

theorem checkWitness_iff [ComputableRingChar F] {ens : Ensemble F P} (description : EnsembleCheck ens)
    (w : EnsembleWitness ens) : description.checkWitness w = true ↔ Holds description w := by
  rw [description.checkWitness_iff, Holds, RowConstraints.allRows_iff, allChannels_iff]

end Clean.Air.Flat.EnsembleWiring
