module

public import ToClean.Air.AssembleCells
public import ToClean.Air.FixedCellConstraints
public import ToClean.Air.EnsembleWiring

/-! # Physical assignments for a fixed ensemble

The verifier owns the component registry. Clean assembles submitted arrays only after
checking each physical shape and its fixed cells. The successful result retains the
entire input and all tables in order.
-/

@[expose] public section

open Clean

namespace Clean.Air.Flat.WitnessGeneration
variable {F : Type} [FiniteField F]

private theorem assembleTables_preserves {cs : List (Component F)} {ss : List (ComponentState F)}
    {built : AssembledTables cs} (ok : assembleTables cs ss = .ok built) :
    built.tables.map Table.table = ss.map fun s => s.rows.toList.map GeneratedRow.values := by
  induction cs generalizing ss with
  | nil =>
    cases ss <;> simp_all [assembleTables]
    subst built
    rfl
  | cons c cs ih =>
    cases ss with
    | nil => simp [assembleTables] at ok
    | cons s ss =>
      rw [assembleTables] at ok
      dsimp only at ok
      split at ok
      · contradiction
      split at ok
      · split at ok
        · cases tail : assembleTables cs ss with
          | error err => simp [tail, bind, Except.bind] at ok
          | ok rest =>
            simp [tail, bind, Except.bind, pure, Except.pure] at ok
            subst built
            simp [ih tail]
        · contradiction
      · contradiction

/-- Structural assembly accepts exactly the submitted header and physical arrays.
In particular unused table suffixes and substitutions cannot disappear in assembly. -/
theorem assembleCells?_eq_some_iff {Public : TypeMap} [ProvableType Public] (ens : Ensemble F Public)
    (header : Public F) (arrays : List (List (Array F))) (w : EnsembleWitness ens) :
    assembleCells? ens header arrays = some w ↔ w.publicInput = header ∧ w.tables.map Table.table = arrays := by
  constructor
  · unfold assembleCells?
    split
    next count =>
      cases made : assembleTables ens.tables (List.zipWith ComponentState.ofCells ens.tables arrays) with
      | error _ => simp
      | ok built =>
        intro found
        cases Option.some.inj found
        refine ⟨rfl, ?_⟩
        rw [EnsembleWitness.ofTables_tables, withDerivedData_map_table, assembleTables_preserves made]
        have recover (cs : List (Component F)) (xs : List (List (Array F))) (len : cs.length = xs.length) :
            (List.zipWith ComponentState.ofCells cs xs).map (fun s => s.rows.toList.map GeneratedRow.values) = xs := by
          induction cs generalizing xs with
          | nil => cases xs <;> simp_all
          | cons c cs ih => cases xs <;> simp_all [ComponentState.ofCells, List.map_map, Function.comp_def]
        exact recover _ _ count.symm
    next => simp
  · rintro ⟨rfl, rfl⟩
    exact assembleCells?_of_witness w

/-- Physical validity before any row or channel checks. Widths and height bounds are
public natural numbers. The fixed cells are arithmetic assertions on the submitted rows. -/
def Fits (c : Component F) (rows : List (Array F)) : Prop :=
  rows.length ≤ UInt64.size ∧ (∀ row ∈ rows, row.size = c.width) ∧ FixedCellConstraints.TableHolds c rows

private theorem fits_tables (tables : List (Table F)) :
    List.Forall₂ Fits (tables.map Table.component) (tables.map Table.table) := by
  induction tables with
  | nil => exact .nil
  | cons t _ ih =>
    exact .cons ⟨t.length_le, t.uniform_width, (FixedCellConstraints.tableHolds_iff ..).mpr t.fixed_rows_match⟩ ih

private theorem tables_of_fits {cs : List (Component F)} {arrays : List (List (Array F))}
    (valid : List.Forall₂ Fits cs arrays) :
    ∃ tables : List (Table F), tables.map Table.component = cs ∧ tables.map Table.table = arrays := by
  induction valid with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons c rs cs arrays head _ ih =>
    obtain ⟨rest, components, values⟩ := ih
    let table : Table F := {
      component := c
      table := rs
      data := { tables := fun _ n => (rs.map (rowPrefix n)).toArray, publicInput := #[] }
      length_le := head.1
      uniform_width := head.2.1
      fixed_rows_match := (FixedCellConstraints.tableHolds_iff ..).mp head.2.2
      data_consistent := rfl }
    exact ⟨table :: rest, congrArg (c :: ·) components, congrArg (rs :: ·) values⟩

/-- The native assembler succeeds exactly when every installed table has its required
width and height and its fixed-column circuits accept. This holds for arbitrary input arrays. -/
theorem assembleCells?_isSome_iff {Public : TypeMap} [ProvableType Public] (ens : Ensemble F Public)
    (header : Public F) (arrays : List (List (Array F))) :
    (assembleCells? ens header arrays).isSome = true ↔ List.Forall₂ Fits ens.tables arrays := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨w, built⟩
    obtain ⟨_, cells⟩ := (assembleCells?_eq_some_iff ..).mp built
    rw [← w.tables_map_component, ← cells]
    exact fits_tables w.tables
  · intro valid
    obtain ⟨ts, registry, cells⟩ := tables_of_fits valid
    refine ⟨EnsembleWitness.ofTables ens ts header registry, (assembleCells?_eq_some_iff ..).mpr ⟨rfl, ?_⟩⟩
    simpa only [EnsembleWitness.ofTables_tables, withDerivedData_map_table] using cells

end Clean.Air.Flat.WitnessGeneration

namespace Clean.Air.Flat.EnsembleWiring
variable {F : Type} [FiniteField F] [ComputableRingChar F] {P : TypeMap} [ProvableType P] {ens : Ensemble F P}

/-- Complete assignment from unchecked arrays, in the same order as the verifier wires. -/
def pack (header : P F) (arrays : List (List (Array F))) : Array F :=
  ((toElements header).toList ++ arrays.flatMap (fun rs => rs.flatMap Array.toList)).toArray

omit [ComputableRingChar F] in
theorem pack_witness (w : EnsembleWitness ens) :
    pack w.publicInput (w.tables.map Table.table) = assignment w := by
  simp [pack, assignment, List.flatMap_map]

/-- The public height vector selects both the row count and every channel occurrence.
Fixed columns, component equations, finite lookups and channel checks read the submitted
arrays. The length witness rules out trailing or truncated physical cells. -/
def AcceptsArrays (description : EnsembleCheck ens) (hs : Vector Nat ens.tables.length)
    (header : P F) (arrays : List (List (Array F))) : Prop :=
  List.Forall₂ WitnessGeneration.Fits ens.tables arrays ∧
  arrays.map List.length = hs.toList ∧ ens.interactionsFit .logUp hs.toList ∧
  List.Forall₂ (fun c rs => ∀ r ∈ rs, RowConstraints.Holds description c (width := r.size) ⟨r, rfl⟩)
    ens.tables arrays ∧
  ∃ len : (pack header arrays).size = width ens hs, ∀ ch ∈ ens.channels,
    ∃ circuit, channel? ens hs ch = some circuit ∧ circuit.Spec ⟨pack header arrays, len⟩

private theorem on_witness (description : EnsembleCheck ens) (w : EnsembleWitness ens) :
    AcceptsArrays description (heights w) w.publicInput (w.tables.map Table.table) ↔
      description.checkWitness w = true := by
  have fit := (WitnessGeneration.assembleCells?_isSome_iff ens w.publicInput (w.tables.map Table.table)).mp
    (by rw [WitnessGeneration.assembleCells?_of_witness]; rfl)
  have rows :
      List.Forall₂ (fun c rs => ∀ r ∈ rs, RowConstraints.Holds description c (width := r.size) ⟨r, rfl⟩)
        ens.tables (w.tables.map Table.table) ↔ w.Constraints := by
    rw [← w.tables_map_component, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact forall₂_congr fun t ht => forall₂_congr fun r _ =>
      RowConstraints.row_iff description t.component (EnsembleWitness.component_mem_tables_of_mem ht)
        ⟨r, rfl⟩ t.data
  have shape : (w.tables.map Table.table).map List.length = (heights w).toList := by
    simp [heights, EnsembleWitness.heights, List.map_map, Function.comp_def]
  simp only [AcceptsArrays, fit, shape, true_and, rows, pack_witness, exists_prop_of_true (assignment_size w),
    allChannels_iff, description.checkWitness_iff]
  rfl

/-- Soundness and completeness of the arithmetic predicates on arbitrary raw arrays
at a verifier-declared shape. Every accepted array reconstructs the exact native witness. -/
theorem acceptsArrays_iff (description : EnsembleCheck ens) (hs : Vector Nat ens.tables.length)
    (header : P F) (arrays : List (List (Array F))) :
    AcceptsArrays description hs header arrays ↔
      ∃ w, WitnessGeneration.assembleCells? ens header arrays = some w ∧ heights w = hs ∧
        description.checkWitness w = true := by
  constructor
  · intro ok
    obtain ⟨w, built⟩ := Option.isSome_iff_exists.mp
      ((WitnessGeneration.assembleCells?_isSome_iff ens header arrays).mpr ok.1)
    obtain ⟨rfl, rfl⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    have shape : heights w = hs := by
      apply Vector.toList_inj.mp
      simpa [heights, EnsembleWitness.heights, List.map_map, Function.comp_def] using ok.2.1
    subst hs
    exact ⟨w, built, rfl, (on_witness description w).mp ok⟩
  · rintro ⟨w, built, rfl, ok⟩
    obtain ⟨rfl, rfl⟩ := (WitnessGeneration.assembleCells?_eq_some_iff ..).mp built
    exact (on_witness description w).mpr ok

end Clean.Air.Flat.EnsembleWiring
