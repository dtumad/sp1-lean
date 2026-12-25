module

public import SP1Clean.Export.InstalledHintAssembly

/-! # Shared LogUp headroom in the installed assembly

Clean checks each registered channel using its verifier count and the sum of the physical
height times the syntactic width of each component. Adding rows therefore spends a common
remaining budget on each channel. These laws use the actual installed components and the
complete height vector in verifier order.
-/

public section

open Clean

namespace SP1Clean.Export.InstalledAssembly
open Circuit Air.Flat

/-- The full verifier height vector associated with the installed table inventory. -/
@[expose] def physicalHeights (context : Context) (rows : Component SP1Field → ℕ) : List ℕ :=
  (assembly context).tables.map rows

/-- The width used by Clean's verifier for a registered channel name, including all repeated emissions. -/
@[expose] def rowOccurrences (table : Component SP1Field) (channel : String) : ℕ :=
  table.operations.interactions.countP (·.channel.name == channel)

/-- Additional occurrences contributed by an arbitrary simultaneous change in physical heights. -/
@[expose] def additionalOccurrences (context : Context) (extra : Component SP1Field → ℕ) (channel : String) : ℕ :=
  ((assembly context).tables.map fun table => extra table * rowOccurrences table channel).sum

/-- Updating all physical heights adds their occurrence counts once to the existing count map.
The base count includes the verifier even when every base table has height zero. -/
theorem interactionCount_add (context : Context) (base extra : Component SP1Field → ℕ) (channel : String) :
    (assembly context).interactionCount channel (physicalHeights context fun table => base table + extra table) =
      (assembly context).interactionCount channel (physicalHeights context base) + additionalOccurrences context extra channel := by
  simp only [Ensemble.interactionCount, physicalHeights, additionalOccurrences, rowOccurrences]
  generalize (assembly context).tables = tables
  induction tables with
  | nil => simp
  | cons table rest ih => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, Nat.add_mul]; omega

/-- Clean's complete registered-channel check is equivalent to the per-channel residual
inequalities for the actual incremental rows. The base capacity test handles empty residuals. -/
theorem interactionsFit_add_iff (context : Context) (base extra : Component SP1Field → ℕ) :
    (assembly context).interactionsFit .logUp (physicalHeights context fun table => base table + extra table) ↔
      ∀ channel ∈ (assembly context).channels,
        let used := (assembly context).interactionCount channel.name (physicalHeights context base)
        used < SP1Prime ∧ additionalOccurrences context extra channel.name ≤ SP1Prime - 1 - used := by
  rw [Ensemble.interactionsFit, List.all_eq_true]
  simp only [Balance.logUp, decide_eq_true_eq, ComputableRingChar.char_eq, ZMod.ringChar_zmod_n, interactionCount_add]
  constructor <;> intro checks ch member <;> specialize checks ch member <;> omega

/-- Count simultaneous row increments additively before applying the verifier bound. -/
theorem additionalOccurrences_add (context : Context) (left right : Component SP1Field → ℕ) (channel : String) :
    additionalOccurrences context (fun t => left t + right t) channel =
      additionalOccurrences context left channel + additionalOccurrences context right channel := by
  simp only [additionalOccurrences]
  generalize (assembly context).tables = tables
  induction tables with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons, List.sum_cons, ih]; simp only [List.map_cons, List.sum_cons, Nat.add_mul]; omega

private theorem single_cost (tables : List (Component SP1Field)) (slot : Component SP1Field) (extra : ℕ) (channel : String)
    (unique : (tables.map (·.circuit.name)).Nodup) (installed : slot ∈ tables) :
    (tables.map fun table => (if table.circuit.name = slot.circuit.name then extra else 0) * rowOccurrences table channel).sum =
      extra * rowOccurrences slot channel := by
  induction tables with
  | nil => simp at installed
  | cons table rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp installed with rfl | later
    · have zero : ∀ t ∈ rest, t.circuit.name ≠ slot.circuit.name := fun t member same =>
        unique.1 (same ▸ List.mem_map_of_mem (f := fun c : Component SP1Field => c.circuit.name) member)
      have erased := List.map_congr_left (l := rest) (fun t member => show (if t.circuit.name = slot.circuit.name then extra else 0) *
        rowOccurrences t channel = 0 by simp [zero t member])
      simp only [List.map_cons, List.sum_cons, ↓reduceIte, erased]
      simp
    · have different : table.circuit.name ≠ slot.circuit.name := fun same =>
        unique.1 (same ▸ List.mem_map_of_mem (f := fun c : Component SP1Field => c.circuit.name) later)
      simp only [List.map_cons, List.sum_cons, ite_eq_right different, Nat.zero_mul, Nat.zero_add]
      exact ih unique.2 later

/-- Add physical rows to the uniquely named installed slot. -/
@[expose] def slotRows (slot : Component SP1Field) (height : ℕ) (table : Component SP1Field) : ℕ :=
  if table.circuit.name = slot.circuit.name then height else 0

/-- An increment to a registered slot contributes its actual row width times its added height. -/
theorem additionalOccurrences_slot (context : Context) (slot : Component SP1Field)
    (installed : slot ∈ (assembly context).tables) (height : ℕ) (channel : String) :
    additionalOccurrences context (slotRows slot height) channel = height * rowOccurrences slot channel :=
  single_cost _ slot height channel (assembly context).unique_names installed

/-- Exact extra physical rows that one installed component can add while all other heights
stay fixed. Channels with zero width impose only the base count test. -/
theorem interactionsFit_grow_iff (context : Context) (base : Component SP1Field → ℕ) (slot : Component SP1Field)
    (installed : slot ∈ (assembly context).tables) (extra : ℕ) :
    (assembly context).interactionsFit .logUp (physicalHeights context fun table =>
      base table + if table.circuit.name = slot.circuit.name then extra else 0) ↔
      ∀ channel ∈ (assembly context).channels,
        let used := (assembly context).interactionCount channel.name (physicalHeights context base)
        let width := rowOccurrences slot channel.name
        used < SP1Prime ∧ (0 < width → extra ≤ (SP1Prime - 1 - used) / width) := by
  rw [interactionsFit_add_iff]
  simp only [additionalOccurrences, single_cost _ slot extra _ (assembly context).unique_names installed]
  constructor <;> intro checks channel member <;> obtain ⟨baseFit, cost⟩ := checks channel member <;> refine ⟨baseFit, ?_⟩
  · intro positive
    exact (Nat.le_div_iff_mul_le positive).mpr cost
  · by_cases positive : 0 < rowOccurrences slot channel.name
    · exact (Nat.le_div_iff_mul_le positive).mp (cost positive)
    · simp [Nat.eq_zero_of_not_pos positive]

end SP1Clean.Export.InstalledAssembly
